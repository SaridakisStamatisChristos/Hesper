"""Write out, step by step, why a set of Hesper files is right.

    python3 scribe.py FILE...     writes build/table.txt and build/certificate.bin

Nothing here is trusted. It works the way hesper.py does, remembers everything
it has already worked out, and records which rule justified each step. If it is
wrong, the machine refuses what it wrote.
"""
import pathlib, sys, threading, time
from array import array
import hesper, table

HERE = pathlib.Path(__file__).resolve().parent


class Certificate:
    def __init__(self, plan):
        self.out = array("I")
        self.fst, self.snd, self.place = [0], [0], {(0, 0): 0}     # cell 0 is the leaf 0
        self.slots = {}
        self.steps = 0
        self.plan = plan

    def cell(self, a, b):               # leaf b when a is 0, else the pair (a-1, b)
        c = self.place.get((a, b))
        if c is None:
            c = self.place[a, b] = len(self.fst)
            self.fst.append(a)
            self.snd.append(b)
            self.out.extend((0, a, b))
        return c

    def leaf(self, n):
        return self.cell(0, n)

    def node(self, *parts):
        out = parts[-1]
        for p in parts[-2::-1]:
            out = self.cell(p + 1, out)
        return out

    def slot(self, k, c):
        if self.slots.get(k) != c:
            self.slots[k] = c
            self.out.extend((1, k, c))

    def rule(self, r, /, **holes):
        """Apply rule r with its holes filled. Returns nothing: the conclusion is implied."""
        where = {}
        for k, t in self.plan.plans[r]:
            where[t] = c = self.instance(t, holes, where)
            self.slot(k, c)
        self.out.extend((2, r))
        self.steps += 1

    def instance(self, t, holes, where):
        if t in where:
            return where[t]
        kind, x, y = table.TREES[t]
        if kind == "leaf":
            return self.leaf(x)
        if kind == "hole":
            return holes[x]
        return self.cell(self.instance(x, holes, where) + 1, self.instance(y, holes, where))


class Scribe:
    def __init__(self, symbols, rules, plan):
        c = self.c = Certificate(plan)
        self.sym = {w: c.leaf(n) for w, n in symbols.items()}
        for w, n in symbols.items():
            c.slot(n, self.sym[w])
        # Rules are found by the judgement they conclude and their order within it.
        self.rules = {}
        for i, (head, _) in enumerate(rules):
            word = list(symbols)[table.TREES[table.TREES[head][1]][1]]
            self.rules.setdefault(word, []).append(i)
        self.memo = {}
        self.nil, self.z = self.sym["nil"], self.sym["z"]
        self.top = self.n("ctx", self.nil, self.nil, self.z)

    def n(self, word, *parts):
        return self.c.node(self.sym[word], *parts)

    def use(self, judgement, i, /, **holes):
        self.c.rule(self.rules[judgement][i], **holes)

    def open(self, c):
        """The two sides of a pair, or (None, None) for a leaf."""
        a = self.c.fst[c]
        return (a - 1, self.c.snd[c]) if a else (None, None)

    def once(self, key, work):
        if key not in self.memo:
            self.memo[key] = work(*key[1:])
        return self.memo[key]

    def Eval(self, e, t):     return self.once(("E", e, t), self.eval)
    def Apply(self, f, x):    return self.once(("A", f, x), self.apply)
    def Same(self, d, x, y):  return self.once(("S", d, x, y), self.same)
    def Infer(self, c, t):    return self.once(("I", c, t), self.infer)
    def Check(self, c, t, a): return self.once(("C", c, t, a), self.check)
    def Max(self, i, j):      return self.once(("M", i, j), self.max)
    def Look(self, g, i):     return self.once(("L", g, i), self.look)

    def eval(self, e, t):
        S = self.sym
        h, rest = self.open(t)
        if h is None:
            self.use("Eval", {S["nat"]: 1, S["zero"]: 2, S["succ"]: 3}[t], e=e)
            return t
        if h == S["sort"]:
            self.use("Eval", 0, e=e, l=rest)
            return t
        if h == S["rec"]:
            self.use("Eval", 4, e=e, l=rest)
            return t
        if h == S["thm"]:
            self.use("Eval", 5, e=e, A=rest)
            return t
        if h == S["lam"]:
            self.use("Eval", 10, e=e, b=rest)
            return self.n("vlam", e, rest)
        if h == S["var"]:
            v, up = self.open(self.open(e)[1])
            _, i = self.open(rest)
            if i is None:
                self.use("Eval", 7, e=up, v=v)
                return v
            w, v = v, self.Eval(up, self.n("var", i))
            self.use("Eval", 8, w=w, e=up, i=i, v=v)
            return v
        a, b = self.open(rest)
        if h == S["def"]:
            v = self.Eval(self.nil, b)
            self.use("Eval", 6, e=e, A=a, t=b, v=v)
            return v
        if h == S["pi"]:
            v = self.Eval(e, a)
            self.use("Eval", 9, e=e, A=a, B=b, a=v)
            return self.n("vpi", v, e, b)
        assert h == S["app"]
        g, y = self.Eval(e, a), self.Eval(e, b)
        v = self.Apply(g, y)
        self.use("Eval", 11, e=e, f=a, x=b, g=g, y=y, v=v)
        return v

    def stuck(self, f, word):
        """The two parts of f when it is (word a b)."""
        h, rest = self.open(f)
        return self.open(rest) if h == self.sym[word] else (None, None)

    def apply(self, f, x):
        S = self.sym
        e, b = self.stuck(f, "vlam")
        if e is not None:
            v = self.Eval(self.n("cons", x, e), b)
            self.use("Apply", 0, e=e, b=b, x=x, v=v)
            return v
        g, q = self.stuck(f, "sp")
        if g is not None:
            g, p = self.stuck(g, "sp")
        if g is not None:
            g, P = self.stuck(g, "sp")
        if g is not None:
            h, l = self.open(g)
            if h == S["rec"]:
                if x == S["zero"]:
                    self.use("Apply", 1, l=l, P=P, p=p, q=q)
                    return p
                s, n = self.stuck(x, "sp")
                if s == S["succ"]:
                    r = self.Apply(f, n)
                    h = self.Apply(q, n)
                    v = self.Apply(h, r)
                    self.use("Apply", 2, l=l, P=P, p=p, q=q, n=n, r=r, h=h, v=v)
                    return v
        self.use("Apply", 3, f=f, x=x)
        return self.n("sp", f, x)

    def same(self, d, x, y):
        S = self.sym
        if x == y:
            self.use("Same", 0, d=d, x=x)
            return True
        kinds = self.open(x)[0], self.open(y)[0]
        up = lambda: self.n("s", d)
        if S["vlam"] in kinds:
            u = self.n("gen", d)
            v, w = self.Apply(x, u), self.Apply(y, u)
            if not self.Same(up(), v, w):
                return False
            self.use("Same", 3, d=d, f=x, g=y, v=v, w=w)
            return True
        if kinds == (S["sp"], S["sp"]):
            (f, a), (g, b) = self.stuck(x, "sp"), self.stuck(y, "sp")
            if not (self.Same(d, f, g) and self.Same(d, a, b)):
                return False
            self.use("Same", 1, d=d, f=f, x=a, g=g, y=b)
            return True
        if kinds == (S["vpi"], S["vpi"]):
            a, rest = self.stuck(x, "vpi")
            e, B = self.open(rest)
            b, rest = self.stuck(y, "vpi")
            f, C = self.open(rest)
            if not self.Same(d, a, b):
                return False
            u = self.n("gen", d)
            v, w = self.Eval(self.n("cons", u, e), B), self.Eval(self.n("cons", u, f), C)
            if not self.Same(up(), v, w):
                return False
            self.use("Same", 2, d=d, a=a, e=e, B=B, b=b, f=f, C=C, v=v, w=w)
            return True
        return False

    def max(self, i, j):
        i1, j1 = self.open(i)[1], self.open(j)[1]
        if i1 is None:
            self.use("Max", 0, j=j)
            return j
        if j1 is None:
            self.use("Max", 1, i=i)
            return i
        k = self.Max(i1, j1)
        self.use("Max", 2, i=i1, j=j1, k=k)
        return self.n("s", k)

    def imax(self, i, j):
        j1 = self.open(j)[1]
        if j1 is None:
            self.use("Imax", 0, i=i)
            return j
        k = self.Max(i, j)
        self.use("Imax", 1, i=i, j=j1, k=k)
        return k

    def look(self, g, i):
        a, up = self.open(self.open(g)[1])
        i1 = self.open(i)[1]
        if i1 is None:
            self.use("Look", 0, a=a, g=up)
            return a
        b, a = a, self.Look(up, i1)
        self.use("Look", 1, b=b, g=up, i=i1, a=a)
        return a

    def fail(self, why):
        raise hesper.Reject(why)

    def parts(self, c):
        g, rest = self.open(self.open(c)[1])
        return g, *self.open(rest)

    def under(self, c, a):
        """The context c with one more unknown, of type a."""
        g, e, d = self.parts(c)
        return self.n("ctx", self.n("cons", a, g), self.n("cons", self.n("gen", d), e), self.n("s", d))

    def level(self, c, t):
        h, l = self.open(self.Infer(c, t))
        return l if h == self.sym["sort"] else self.fail("not a type")

    def infer(self, c, t):
        S = self.sym
        h, rest = self.open(t)
        if t == S["nat"]:
            self.use("Infer", 1, c=c)
            return self.n("sort", self.n("s", self.z))
        if t == S["zero"]:
            self.use("Infer", 2, c=c)
            return S["nat"]
        if t == S["succ"]:
            self.use("Infer", 3, c=c)
            return self.n("vpi", S["nat"], self.nil, S["nat"])
        if h == S["sort"]:
            self.use("Infer", 0, c=c, l=rest)
            return self.n("sort", self.n("s", rest))
        if h == S["rec"]:
            v = self.once(("R", rest), self.rec_type)
            self.use("Infer", 4, c=c, l=rest, v=v)
            return v
        if h == S["thm"]:
            a = self.memo["Thm", rest]
            self.use("Infer", 6, c=c, A=rest, a=a)
            return a
        g, e, d = self.parts(c)
        if h == S["var"]:
            a = self.Look(g, rest)
            self.use("Infer", 7, g=g, e=e, d=d, i=rest, a=a)
            return a
        x, y = self.open(rest) if rest is not None else (None, None)
        if h == S["def"]:
            a = self.memo["Def", x, y]
            self.use("Infer", 5, c=c, A=x, t=y, a=a)
            return a
        if h == S["pi"]:
            i, a = self.level(c, x), self.Eval(e, x)
            j = self.level(self.under(c, a), y)
            k = self.imax(i, j)
            self.use("Infer", 8, g=g, e=e, d=d, A=x, B=y, i=i, j=j, k=k, a=a)
            return self.n("sort", k)
        if h == S["app"]:
            a, rest = self.stuck(self.Infer(c, x), "vpi")
            if a is None:
                self.fail("not a function")
            h, B = self.open(rest)
            self.Check(c, y, a)
            v = self.Eval(e, y)
            b = self.Eval(self.n("cons", v, h), B)
            self.use("Infer", 9, g=g, e=e, d=d, f=x, x=y, a=a, h=h, B=B, v=v, b=b)
            return b
        self.fail("no type can be read off")

    def rec_type(self, l):
        v = self.Eval(self.nil, self.c.instance(self.rec_body, {"l": l}, {}))
        self.use("RecType", 0, l=l, v=v)
        return v

    def check(self, c, t, a):
        g, e, d = self.parts(c)
        h, body = self.open(t)
        if h == self.sym["lam"]:
            x, rest = self.stuck(a, "vpi")
            if x is None:
                self.fail("no function is wanted here")
            h, B = self.open(rest)
            b = self.Eval(self.n("cons", self.n("gen", d), h), B)
            self.Check(self.under(c, x), body, b)
            self.use("Check", 0, g=g, e=e, d=d, t=body, a=x, h=h, B=B, b=b)
            return
        b = self.Infer(c, t)
        if not self.Same(d, b, a):
            self.fail("the types differ")
        self.use("Check", 1, g=g, e=e, d=d, t=t, a=a, b=b)

    def declare(self, kind, A, t):
        A, t = self.copy(A), self.copy(t)
        l = self.level(self.top, A)
        if kind == "theorem" and l != self.z:
            self.fail("a theorem must state a Prop")
        a = self.Eval(self.nil, A)
        self.Check(self.top, t, a)
        if kind == "def":
            self.use("Def", 0, A=A, t=t, a=a, l=l)
            self.memo["Def", A, t] = a
        else:
            self.use("Thm", 0, A=A, t=t, a=a)
            self.memo["Thm", A] = a
        return A, a

    def copy(self, t):                  # a tree from table.py, as a cell
        if t not in self.memo:
            self.memo[t] = self.c.instance(t, {}, self.memo)
        return self.memo[t]


def write(paths, claims=None, log=print):
    """Returns (table text, certificate). `claims` picks theorems by name; default all."""
    symbols, rules = table.read_rules((HERE / "rules.txt").read_text())
    translate = table.Translator(symbols)
    files = [(p, translate.file(pathlib.Path(p).read_text())) for p in paths]
    stated = [A for _, ds in files for kind, x, A, _ in ds
              if kind == "theorem" and (claims is None or x in claims)]
    plan = table.Table(symbols, rules, stated)
    s = Scribe(symbols, rules, plan)
    premise = rules[s.rules["RecType"][0]][1][0]        # (Eval nil t v), and we want t
    s.rec_body = table.TREES[table.TREES[table.TREES[premise][2]][2]][1]
    holes = {}
    for path, declarations in files:
        for kind, x, A, t in declarations:
            try:
                _, a = s.declare(kind, A, t)
            except hesper.Reject as e:
                raise hesper.Reject(f"{kind} {x}: {e}") from None
            holes[f"meaning of {A}"] = a
        log(f"  {path}: {s.c.steps:,} steps so far")
    s.c.rule(len(rules), **holes)
    return plan, s.c.out


def main():
    start = time.time()
    build = HERE / "build"
    build.mkdir(exist_ok=True)
    for old in ("table.txt", "certificate.bin"):        # never leave a stale answer behind
        (build / old).unlink(missing_ok=True)
    plan, out = write(sys.argv[1:])
    (build / "table.txt").write_text(plan.text())
    with open(build / "certificate.bin", "wb") as f:
        out.tofile(f)
    print(f"{len(plan.start) - 1} rules, {len(out):,} numbers, {time.time() - start:.0f} s")

if __name__ == "__main__":
    status = []
    sys.setrecursionlimit(1_000_000)
    threading.stack_size(1 << 30)
    worker = threading.Thread(target=lambda: (main(), status.append(0)))
    worker.start()
    worker.join()
    sys.exit(0 if status else 1)
