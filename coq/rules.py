"""Rewrite rules.txt as a Coq definition of "derivable", one constructor per rule.

    python3 coq/rules.py > coq/Rules.v
"""
import pathlib, sys
HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import table

symbols, rules = table.read_rules((HERE.parent / "rules.txt").read_text())
word = {n: w for w, n in symbols.items()}

def show(t):
    kind, x, y = table.TREES[t]
    return {"leaf": lambda: f"#{word[x]}", "hole": lambda: f"{x}_", "pair": lambda: f"({show(x)} & {show(y)})"}[kind]()

def holes(t, seen):
    kind, x, y = table.TREES[t]
    if kind == "hole" and x not in seen:
        seen.append(x)
    elif kind == "pair":
        holes(x, seen), holes(y, seen)
    return seen

print("(* Written by coq/rules.py from rules.txt. Do not edit. *)\nFrom Hesper Require Import Terms.\n")
print('Notation "a & b" := (pair a b) (at level 60, right associivity).'.replace("associivity", "associativity"))
for w, n in symbols.items():
    print(f"Notation \"'#{w}'\" := (leaf {n}).")
print("\nInductive Derivable : tree -> Prop :=")
for i, (head, body) in enumerate(rules):
    names = []
    for t in [head] + body:
        holes(t, names)
    left = "".join(f"\n    Derivable {show(t)} ->" for t in body)
    print(f"| rule{i} : forall {' '.join(x + '_' for x in names)},{left}\n    Derivable {show(head)}")
print(".")
