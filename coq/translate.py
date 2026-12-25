"""Rewrite Hesper files as Coq, for a second opinion.

    python3 coq/translate.py FILE... > second_opinion.v

Nothing clever happens here. Every declaration keeps its name, its statement and
its proof, and Coq is asked to check them with its own kernel.
"""
import pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent))
import hesper

KEYWORDS = {"at", "as", "in", "end", "fix", "cofix", "let", "match", "return", "then", "else", "if",
            "with", "where", "using", "Set", "SProp", "exists", "exists2", "IF", "for"}

def name(x):
    return x + "_" if x in KEYWORDS else x

def coq(t, tight=False):
    match t:
        case hesper.Sort(0):
            return "Prop"
        case hesper.Sort(_):
            return "Type"
        case hesper.Rec(u):
            return "rec0" if u == 0 else "rec1"
        case hesper.Name(x):
            return name(x)
        case hesper.App(f, a):
            s = f"{coq(f, not isinstance(f, hesper.App))} {coq(a, True)}"
        case hesper.Fun(x, b):
            s = f"fun {name(x)} => {coq(b)}"
        case hesper.Forall(x, A, B):
            s = f"forall {name(x)} : {coq(A)}, {coq(B)}"
    return f"({s})" if tight else s

def main():
    print("""(* Written by coq/translate.py. Every definition and proof below is Hesper's. *)
Module Hesper.
Definition Nat : Type := nat.
Definition zero : Nat := O.
Definition succ : Nat -> Nat := S.
Definition rec0 := nat_ind.
Definition rec1 := nat_rect.
""")
    last = []
    for path in sys.argv[1:]:
        p = hesper.Parser(pathlib.Path(path).read_text())
        print(f"(* {pathlib.Path(path).name} *)")
        while p.peek():
            kind, x = p.take(), p.name()
            p.take(":")
            T = p.term()
            p.take(":=")
            t = p.term()
            if kind == "def":
                print(f"Definition {name(x)} : {coq(T)} := {coq(t)}.")
            else:
                # `alive` is a long run of the machine: let Coq compute it before looking.
                first = "vm_compute. " if x == "alive" else ""
                print(f"Theorem {name(x)} : {coq(T)}.\nProof. {first}exact ({coq(t)}). Qed.")
                last.append(name(x))
    print("End Hesper.")
    for x in last:
        print(f"Print Assumptions Hesper.{x}.")

main()
