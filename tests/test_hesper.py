"""Two questions: does Hesper refuse false proofs, and would we notice if it stopped?

1. Every file in the library must be accepted.
2. Every entry in LIES must be refused, and for the reason given.
3. Every entry in SABOTAGE breaks one rule of the kernel. Parts 1 and 2 must
   notice each one. A sabotage nobody notices is a rule nobody is testing.
"""
import pathlib, sys, types

HERE = pathlib.Path(__file__).resolve().parent.parent
KERNEL = (HERE / "hesper.py").read_text()
FILES = ["1_logic.hsp", "2_arithmetic.hsp", "3_euclid.hsp"]
LIBRARY = [(HERE / f).read_text() for f in FILES]
sys.setrecursionlimit(20_000)

# (name, attempted lie, words the refusal must contain)
LIES = [
    ("false from nothing", "theorem x : False := x", "nothing is called x"),
    ("a proof of something else", "theorem x : False := zero_not_succ", "does not have the type"),
    ("two and two is five",
     "theorem x : Eq Nat (add (succ one) (succ one)) (succ (succ (succ (succ one)))) := refl Nat (succ (succ (succ (succ one))))",
     "does not have the type"),
    ("zero is one", "theorem x : Eq Nat zero one := refl Nat zero", "does not have the type"),
    ("all numbers are equal", "theorem x : forall (a b : Nat), Eq Nat a b := fun a b => refl Nat a", "does not have the type"),
    ("Type : Type", "def x : Type := Type", "does not have the type"),
    ("Prop : Prop", "def x : Prop := Prop", "does not have the type"),
    ("a type quantifying over its own universe", "def x : Type := forall (A : Type), A -> A", "does not have the type"),
    ("the same, domain and body swapped", "def x : Type := Nat -> Type", "does not have the type"),
    ("induction with a missing base case",
     "theorem x : forall (n : Nat), Lt n zero := rec0 (fun n => Lt n zero) (fun P p => p) (fun n h => h)", "wanted here"),
    ("induction with a dishonest step",
     "theorem x : forall (n : Nat), Eq Nat n zero := rec0 (fun n => Eq Nat n zero) (refl Nat zero) (fun n h => h)", "does not have the type"),
    ("induction into the wrong universe",
     "def x : Nat -> Prop := rec0 (fun _ => Prop) True (fun _ _ => False)", "does not have the type"),
    ("argument of the wrong type", "theorem x : Eq Nat zero zero := refl Prop zero", "does not have the type"),
    ("number used as a function", "def x : Nat := zero zero", "is not a function"),
    ("function where a number is due", "def x : Nat := fun a => a", "no function is wanted"),
    ("number used as a statement", "theorem x : zero := zero", "is not a type"),
    ("definition posing as a theorem", "theorem x : Nat := zero", "must state a Prop"),
    ("redefining False", "def False : Prop := True", "that name is taken"),
    ("redefining Nat", "def Nat : Type := Prop", "that name is taken"),
    ("hiding a name inside a statement", "theorem x : forall (False : Prop), False -> False := fun F h => h", "already means something"),
    ("hiding a name inside a proof", "theorem x : forall (a b : Prop), a -> b -> b := fun a b h h => h", "already means something"),
    ("naming the unnameable", "theorem x : False -> False := fun _ => _", "nothing is called _"),
    ("two unknowns taken for one", "theorem x : forall (A B : Prop), A -> B := fun A B a => a", "does not have the type"),
    ("two functions taken for one",
     "theorem x : Eq (Nat -> Nat) succ (fun n => n) := refl (Nat -> Nat) succ", "does not have the type"),
    ("shorter application taken for a longer one",
     "theorem x : forall (f : Nat -> Prop), f zero -> f one := fun f h => h", "does not have the type"),
    ("arrows with different targets",
     "theorem x : forall (A B C : Prop), (A -> B) -> A -> C := fun A B C h => h", "does not have the type"),
    ("arrows with different sources",
     "theorem x : forall (A B C : Prop), (A -> C) -> B -> C := fun A B C h => h", "does not have the type"),
    ("Prop taken for Type", "theorem x : (Prop -> False) -> Type -> False := fun h => h", "does not have the type"),
    ("asking for an axiom", "axiom x : False", "expected def or theorem"),
    ("an unfinished proof", "theorem x : True :=", "expected a term"),
    ("a stray token", "theorem x : True := fun P p => p )", "expected def or theorem"),
    ("a comment that looks like a new line", "theorem x : --\u2028 False := y\u2028--\n True := fun P p => p", "invisible character"),
    ("text that reads backwards", "theorem x : -- \u202e eslaF\n True := fun P p => p", "invisible character"),
    ("a paradox that needs Type : Type", "def x : Type := forall (X : Type), (((X -> Prop) -> Prop) -> X) -> (X -> Prop) -> Prop", "does not have the type"),
    ("a number read out of a proof", "def x : forall (A B : Prop), Or A B -> Nat := fun A B h => h Nat (fun _ => zero) (fun _ => one)", "does not have the type"),
    ("a look-alike letter", "theorem x : F\u0430lse := x", "unreadable character"),
]

# (rule being broken, original text, broken text)
SABOTAGE = [
    ("Sort n lives one level up", "return Sort(u + 1)", "return Sort(u)"),
    ("Forall takes the larger level", "max(i, j)", "j"),
    ("Forall takes the larger level (2)", "max(i, j)", "i"),
    ("Forall into Prop is a Prop", "0 if j == 0 else max(i, j)", "max(i, j)"),
    ("arguments are checked", "            check(a, F.domain, scope)\n", ""),
    ("the final type is compared", "elif not same(infer(t, scope), want):", "elif infer(t, scope) is None:"),
    ("a Fun needs a function type", "check(t.body, want.body(v)", "check(t.body, want.domain"),
    ("Pi compares domains", "same(a.domain, b.domain) and ", ""),
    ("Pi compares bodies", " and same(a.body(v), b.body(v))", ""),
    ("Atoms compare heads", "a.head == b.head and ", ""),
    ("Atoms compare arguments", "and all(same(x, y) for x, y in zip(a.args, b.args))", ""),
    ("Sorts compare levels", "isinstance(a, Sort) and a == b", "isinstance(a, Sort) and isinstance(b, Sort)"),
    ("unknowns are distinct", "return Atom(next(counter))", "return Atom(0)"),
    ("recursion at zero", "        return z\n", "        return n\n"),
    ("recursion at succ", "recurse(level, P, z, s, m))", "z)"),
    ("induction has a base case", "P zero -> (forall", "(forall"),
    ("induction steps upward", "P n -> P (succ n)", "P n -> P n"),
    ("induction respects its universe", "Nat -> Sort{u}", "Nat -> Sort1"),
    ("a theorem states a Prop", 'if kind == "theorem" and level != 0', "if False"),
    ("a declared type is a type", "raise Reject(f\"{show(t)} is not a type\")", "return 0"),
    ("a declaration cannot reuse a name", 'if x in scope or x == "_":\n                raise Reject("that name is taken")', "if False:\n                pass"),
    ("a binder cannot reuse a name", 'if x in scope and x != "_":', "if False:"),
    ("_ cannot be referred to", 'if x not in scope or x == "_":', "if x not in scope:"),
    ("definitions unfold", 'evaluate(t, scope) if kind == "def" else Atom(x)', "Atom(x)"),
    ("invisible characters are refused", 'if not c.isprintable() and c not in "\\n\\t":', "if False:"),
    ("the proof is checked at all", "            check(t, want, scope)\n", ""),
]

def load(source):
    k = types.ModuleType("kernel")
    sys.modules["kernel"] = k       # dataclasses looks its module up here
    exec(compile(source, "kernel", "exec"), k.__dict__)
    return k

def complaints(source, stop_at_first=False):
    """Everything wrong with this version of the kernel, as readable lines."""
    k, scope, bad = load(source), None, []
    try:
        scope = k.START
        for text in LIBRARY:
            scope = k.check_source(text, scope)
    except Exception as e:
        return [f"library refused: {str(e)[:70]}"]
    for name, lie, reason in LIES:
        try:
            k.check_source(lie, scope)
            bad.append(f"ACCEPTED A LIE: {name}")
        except k.Reject as e:
            if reason not in str(e):
                bad.append(f"{name}: refused, but because: {e}")
        except Exception as e:
            bad.append(f"{name}: crashed with {type(e).__name__}")
        if bad and stop_at_first:
            break
    return bad

def main():
    bad = complaints(KERNEL)
    for line in bad:
        print("  FAIL ", line)
    print(f"library accepted, {len(LIES)} lies tried, {len(bad)} complaints")
    missed = 0
    for rule, old, new in SABOTAGE:
        assert KERNEL.count(old) == 1, f"sabotage does not apply exactly once: {rule}"
        found = complaints(KERNEL.replace(old, new), stop_at_first=True)
        missed += not found
        print(f"  {'noticed' if found else 'MISSED '}  {rule}: {found[0] if found else ''}")
    print(f"{len(SABOTAGE)} sabotages, {missed} missed")
    return 1 if bad or missed else 0

if __name__ == "__main__":
    sys.exit(main())
