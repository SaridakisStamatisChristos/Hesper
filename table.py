"""Turn the rules, and a claim, into the numbers the machine reads.

This file is trusted: it decides what the machine is asked. The claim is that
every listed statement A is derivable as (Thm A a), for some a.
"""
import re
import hesper

LEAF, PAIR, PROVEN, PROVE, CLAIM = 1, 2, 3, 4, 5

# ---- Trees -------------------------------------------------------------------
# A tree is a leaf (a number), a pair of trees, or a hole that any tree fills.
# Each different tree is kept once and named by its place in this list.

TREES, PLACE = [], {}

def keep(kind, x, y=None):
    if (kind, x, y) not in PLACE:
        PLACE[kind, x, y] = len(TREES)
        TREES.append((kind, x, y))
    return PLACE[kind, x, y]

def leaf(n):
    return keep("leaf", n)

def hole(name):
    return keep("hole", name)

def node(*parts):               # (f x y z) is f paired with (x paired with (y paired with z))
    out = parts[-1]
    for p in reversed(parts[:-1]):
        out = keep("pair", p, out)
    return out

def number(symbols, n):
    out = leaf(symbols["z"])
    for _ in range(n):
        out = node(leaf(symbols["s"]), out)
    return out


# ---- Rules -------------------------------------------------------------------

def read_rules(text):
    """Returns ({symbol: leaf number}, [(conclusion, [premise])])."""
    symbols, rules = {}, []

    def tree(tokens):
        t = tokens.pop(0)
        if t == "(":
            parts = []
            while tokens[0] != ")":
                parts.append(tree(tokens))
            tokens.pop(0)
            return node(*parts)
        assert t != ")"
        if t.isdigit():
            return number(symbols, int(t))
        return leaf(symbols[t]) if t in symbols else hole(t)

    for line in text.splitlines():
        tokens = re.findall(r"[()]|[^\s()]+", line.split(";")[0])
        if tokens[:1] == ["symbols"]:
            for word in tokens[1:]:
                assert word not in symbols
                symbols[word] = len(symbols)
        elif tokens:
            head = tree(tokens)
            assert tokens.pop(0) == "<-"
            body = []
            while tokens:
                body.append(tree(tokens))
            rules.append((head, body))
    return symbols, rules


class Table:
    """The rows of every rule, where each rule starts, and which slot holds what."""

    def __init__(self, symbols, rules, claims):
        self.start, self.rows = [], []
        self.plans = []                 # per rule: [(slot, tree)], parts before wholes
        self.free = len(symbols)        # slot n is kept for the leaf n
        for head, body in rules:
            self.begin()
            premises = [self.slot(t) for t in body]
            goal = self.slot(head)
            self.rows += [(PROVEN, k, 0, 0) for k in premises] + [(PROVE, goal, 0, 0)]
        self.begin()                    # the last rule: these statements, therefore the claim
        for A in claims:
            k = self.slot(node(leaf(symbols["Thm"]), A, hole(f"meaning of {A}")))
            self.rows.append((PROVEN, k, 0, 0))
        self.rows.append((CLAIM, 0, 0, 0))

    def begin(self):
        self.start.append(len(self.rows))
        self.plans.append([])
        self.seen = {}

    def slot(self, t):
        """Demand that some slot holds an instance of t, and say which slot."""
        if t in self.seen:
            return self.seen[t]
        kind, x, y = TREES[t]
        if kind == "leaf":
            k = x
            self.rows.append((LEAF, k, x, 0))
        else:
            sides = [self.slot(x), self.slot(y)] if kind == "pair" else []
            k, self.free = self.free, self.free + 1
            self.plans[-1].append((k, t))
            if kind == "pair":
                self.rows.append((PAIR, k, *sides))
        self.seen[t] = k
        return k

    def text(self):
        columns = [self.start] + [list(c) for c in zip(*self.rows)]
        return "".join(f"{len(c)} {' '.join(map(str, c))}\n" for c in columns)


# ---- Hesper terms --------------------------------------------------------------

class Translator:
    """Named Hesper terms to the trees of rules.txt."""

    def __init__(self, symbols):
        self.symbols = symbols
        self.globals = {"Nat": self.leaf("nat"), "zero": self.leaf("zero"), "succ": self.leaf("succ")}

    def leaf(self, word):
        return leaf(self.symbols[word])

    def binder(self, x, names):
        if x != "_" and (x in names or x in self.globals):
            raise hesper.Reject(f"the name {x} already means something here")
        return (x, *names)

    def term(self, t, names=()):
        match t:
            case hesper.Sort(u):
                return node(self.leaf("sort"), number(self.symbols, u))
            case hesper.Rec(u):
                return node(self.leaf("rec"), number(self.symbols, u))
            case hesper.Name(x):
                if x != "_" and x in names:
                    return node(self.leaf("var"), number(self.symbols, names.index(x)))
                if x not in self.globals:
                    raise hesper.Reject(f"nothing is called {x}")
                return self.globals[x]
            case hesper.Forall(x, A, B):
                return node(self.leaf("pi"), self.term(A, names), self.term(B, self.binder(x, names)))
            case hesper.Fun(x, b):
                return node(self.leaf("lam"), self.term(b, self.binder(x, names)))
            case hesper.App(f, a):
                return node(self.leaf("app"), self.term(f, names), self.term(a, names))

    def file(self, source):
        """[(kind, name, type, body)] for each declaration, as trees."""
        out, p = [], hesper.Parser(source)
        while p.peek():
            kind, x = p.take(), p.name()
            if kind not in ("def", "theorem") or x in self.globals or x == "_":
                raise hesper.Reject(f"bad declaration of {x}")
            p.take(":")
            A = self.term(p.term())
            p.take(":=")
            t = self.term(p.term())
            self.globals[x] = node(self.leaf("def"), A, t) if kind == "def" else node(self.leaf("thm"), A)
            out.append((kind, x, A, t))
        return out
