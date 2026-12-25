"""Hesper: a proof checker you can read in one evening.

A statement is a type. A proof is a term of that type. Checking a proof is
therefore type checking, and this file is all of it. There is no way to declare
an axiom: whatever is accepted was built from the rules below and nothing else.

Read it in order: terms, values, meaning, sameness, the rules, the grammar.
"""
import itertools, re, sys, threading
from dataclasses import dataclass
from typing import Any, Callable


class Reject(Exception):
    """The only way to say no. Any other crash is also a no, never a yes."""


# ---- Terms: what is written ------------------------------------------------

@dataclass(frozen=True)
class Sort:                 # Prop is Sort 0, Type is Sort 1, then Sort2, Sort3...
    level: int

@dataclass(frozen=True)
class Name:
    text: str

@dataclass(frozen=True)
class Rec:                  # induction and recursion on Nat, into Sort `level`
    level: int

@dataclass(frozen=True)
class Forall:               # forall (name : domain), body.  A -> B is the same
    name: str               # thing with a name nobody uses.
    domain: Any
    body: Any

@dataclass(frozen=True)
class Fun:                  # fun name => body
    name: str
    body: Any

@dataclass(frozen=True)
class App:
    fun: Any
    arg: Any


# ---- Values: what it means -------------------------------------------------
# Binders become Python functions, so there is no substitution code here, and
# no variable-capture bug to look for. A Sort is its own value.

@dataclass(frozen=True)
class Pi:                   # the value of a Forall
    domain: Any
    body: Callable

@dataclass(frozen=True)
class Lam:                  # the value of a Fun
    body: Callable

@dataclass(frozen=True)
class Atom:                 # a head that cannot compute, and what it is applied to
    head: Any
    args: tuple = ()

counter = itertools.count()

def fresh():                # an unknown, different from every other value
    return Atom(next(counter))

def apply(f, a):
    if isinstance(f, Lam):
        return f.body(a)
    if isinstance(f, Atom):
        return Atom(f.head, f.args + (a,))
    raise Reject("applied something that is not a function")

def recurse(level, P, z, s, n):
    if isinstance(n, Atom) and n.head == "zero":
        return z
    if isinstance(n, Atom) and n.head == "succ":
        m, = n.args
        return apply(apply(s, m), recurse(level, P, z, s, m))
    return Atom(("rec", level), (P, z, s, n))

# A scope maps each name to a pair: (its value, its type).

def evaluate(t, scope):
    match t:
        case Sort():
            return t
        case Name(x):
            return scope[x][0]
        case Rec(u):
            return Lam(lambda P: Lam(lambda z: Lam(lambda s: Lam(
                lambda n: recurse(u, P, z, s, n)))))
        case Forall(x, A, B):
            return Pi(evaluate(A, scope), lambda v: evaluate(B, {**scope, x: (v, None)}))
        case Fun(x, b):
            return Lam(lambda v: evaluate(b, {**scope, x: (v, None)}))
        case App(f, a):
            return apply(evaluate(f, scope), evaluate(a, scope))


# ---- Sameness: when two values are equal by computation alone --------------

def same(a, b):
    if isinstance(a, Lam) or isinstance(b, Lam):
        v = fresh()
        return same(apply(a, v), apply(b, v))
    if isinstance(a, Pi) and isinstance(b, Pi):
        v = fresh()
        return same(a.domain, b.domain) and same(a.body(v), b.body(v))
    if isinstance(a, Atom) and isinstance(b, Atom):
        return (a.head == b.head and len(a.args) == len(b.args)
                and all(same(x, y) for x, y in zip(a.args, b.args)))
    return isinstance(a, Sort) and a == b


# ---- The rules -------------------------------------------------------------

def bind(scope, x, value, type_):
    if x in scope and x != "_":
        raise Reject(f"the name {x} already means something here")
    return {**scope, x: (value, type_)}

def infer(t, scope):
    """The type of t, or Reject."""
    match t:
        case Sort(u):
            return Sort(u + 1)
        case Name(x):
            if x not in scope or x == "_":
                raise Reject(f"nothing is called {x}")
            return scope[x][1]
        case Rec(u):
            return evaluate(rec_type(u), START)
        case Forall(x, A, B):
            i = sort_of(A, scope)
            j = sort_of(B, bind(scope, x, fresh(), evaluate(A, scope)))
            return Sort(0 if j == 0 else max(i, j))
        case App(f, a):
            F = infer(f, scope)
            if not isinstance(F, Pi):
                raise Reject(f"{show(f)} is not a function")
            check(a, F.domain, scope)
            return F.body(evaluate(a, scope))
        case Fun():
            raise Reject(f"cannot tell what type is meant for {show(t)}")

def check(t, want, scope):
    """Return quietly if t has type `want`, or Reject."""
    if isinstance(t, Fun):
        if not isinstance(want, Pi):
            raise Reject(f"{show(t)} is a function, and no function is wanted here")
        v = fresh()
        check(t.body, want.body(v), bind(scope, t.name, v, want.domain))
    elif not same(infer(t, scope), want):
        raise Reject(f"{show(t)} does not have the type wanted here")

def sort_of(t, scope):
    S = infer(t, scope)
    if not isinstance(S, Sort):
        raise Reject(f"{show(t)} is not a type")
    return S.level

NAT = Atom("Nat")
START = {"Nat": (NAT, Sort(1)),
         "zero": (Atom("zero"), NAT),
         "succ": (Atom("succ"), Pi(NAT, lambda _: NAT))}

def rec_type(u):
    return parse_term(f"""forall (P : Nat -> Sort{u}),
        P zero -> (forall (n : Nat), P n -> P (succ n)) -> forall (n : Nat), P n""")


# ---- The grammar -----------------------------------------------------------
#   file  = { ("def" | "theorem") name ":" term ":=" term }
#   term  = "fun" name+ "=>" term
#         | "forall" { "(" name+ ":" term ")" }+ "," term
#         | apply [ "->" term ]
#   apply = atom+         atom = name | Prop | Type | SortN | recN | "(" term ")"

TOKEN = re.compile(r"\s+|--[^\n]*|(:=|=>|->|[():,]|[A-Za-z_][A-Za-z0-9_]*)")
MARKS = {":=", "=>", "->", "(", ")", ":", ",", ""}
WORDS = {"def", "theorem", "fun", "forall"}

def tokenize(source):
    for c in source:            # what you see must be what is checked, comments included
        if not c.isprintable() and c not in "\n\t":
            raise Reject(f"invisible character {c!r}")
    out, at = [], 0
    while at < len(source):
        m = TOKEN.match(source, at)
        if not m:
            raise Reject(f"unreadable character {source[at]!r}")
        if m[1]:
            out.append(m[1])
        at = m.end()
    return out + [""]       # "" marks the end

class Parser:
    def __init__(self, source):
        self.tokens = tokenize(source)[::-1]

    def peek(self):
        return self.tokens[-1]

    def take(self, expected=None):
        if expected is not None and self.peek() != expected:
            raise Reject(f"expected {expected!r}, found {self.peek()!r}")
        return self.tokens.pop()

    def name(self):
        x = self.take()
        if x in MARKS | WORDS or not isinstance(leaf(x), Name):
            raise Reject(f"{x!r} cannot be used as a name")
        return x

    def names(self, end):
        xs = [self.name()]
        while self.peek() != end:
            xs.append(self.name())
        self.take(end)
        return xs

    def term(self):
        if self.peek() == "fun":
            self.take()
            xs = self.names("=>")
            t = self.term()
            for x in reversed(xs):
                t = Fun(x, t)
            return t
        if self.peek() == "forall":
            self.take()
            binders = []
            while self.peek() != "," or not binders:
                self.take("(")
                xs = self.names(":")
                A = self.term()
                self.take(")")
                binders += [(x, A) for x in xs]
            self.take(",")
            t = self.term()
            for x, A in reversed(binders):
                t = Forall(x, A, t)
            return t
        t = self.atom()
        while self.peek() == "(" or self.peek() not in MARKS | WORDS:
            t = App(t, self.atom())
        if self.peek() == "->":
            self.take()
            return Forall("_", t, self.term())
        return t

    def atom(self):
        if self.peek() == "(":
            self.take()
            t = self.term()
            self.take(")")
            return t
        if self.peek() in MARKS | WORDS:
            raise Reject(f"expected a term, found {self.peek()!r}")
        return leaf(self.take())

def leaf(x):
    if x in ("Prop", "Type"):
        return Sort(("Prop", "Type").index(x))
    if m := re.fullmatch(r"(Sort|rec)([0-9]+)", x):
        return (Sort if m[1] == "Sort" else Rec)(int(m[2]))
    return Name(x)

def parse_term(source):
    p = Parser(source)
    t = p.term()
    p.take("")
    return t


# ---- Checking a file -------------------------------------------------------

def check_source(source, scope=START, report=lambda line: None):
    """Check every declaration in order. Returns the scope, or raises Reject."""
    p = Parser(source)
    while p.peek():
        kind = p.take()
        if kind not in ("def", "theorem"):
            raise Reject(f"expected def or theorem, found {kind!r}")
        x = p.name()
        try:
            if x in scope or x == "_":
                raise Reject("that name is taken")
            p.take(":")
            T = p.term()
            p.take(":=")
            t = p.term()
            level = sort_of(T, scope)
            if kind == "theorem" and level != 0:
                raise Reject("a theorem must state a Prop")
            want = evaluate(T, scope)
            check(t, want, scope)
        except Reject as e:
            raise Reject(f"{kind} {x}: {e}") from None
        # A definition can be unfolded. A theorem is only ever known by its statement.
        scope = {**scope, x: (evaluate(t, scope) if kind == "def" else Atom(x), want)}
        if kind == "theorem":
            report(f"  proved  {x} : {show(T)}")
    return scope


# ---- Printing: used in messages only, never to decide anything -------------

def show(t, tight=False):
    match t:
        case Sort(u):
            return ("Prop", "Type")[u] if u < 2 else f"Sort{u}"
        case Name(x):
            return x
        case Rec(u):
            return f"rec{u}"
        case App(f, a):
            s = f"{show(f, isinstance(f, (Fun, Forall)))} {show(a, True)}"
        case Fun(x, b):
            s = f"fun {x} => {show(b)}"
        case Forall("_", A, B):
            s = f"{show(A, isinstance(A, (Fun, Forall)))} -> {show(B)}"
        case Forall(x, A, B):
            s = f"forall ({x} : {show(A)}), {show(B)}"
    return f"({s})" if tight else s


def main():
    if not sys.argv[1:]:
        print("usage: python3 hesper.py FILE...   (checked in order, as one text)")
        return 2
    scope, count = START, 0
    def report(line):
        nonlocal count
        count += 1
        print(line)
    try:
        for path in sys.argv[1:]:
            print(path)
            with open(path, encoding="utf-8") as f:
                scope = check_source(f.read(), scope, report)
    except Reject as e:
        print(f"NO. {e}")
        return 1
    if not count:
        print("NOTHING CLAIMED. There is no theorem here.")
        return 1
    print(f"YES. {count} theorems, 0 axioms.")
    return 0

if __name__ == "__main__":
    # Proofs nest deeply, so run on a thread with room for it.
    status = [1]
    sys.setrecursionlimit(100_000)
    threading.stack_size(512 * 1024 * 1024)
    worker = threading.Thread(target=lambda: status.__setitem__(0, main()))
    worker.start()
    worker.join()
    sys.exit(status[0])
