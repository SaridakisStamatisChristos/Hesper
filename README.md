# Hesper

A proof checker you can read in one evening.

Give it a claim and a proof. It says YES or NO. It does not search, guess, or
help. It is one file, `hesper.py`, about 360 lines including comments, and it
uses nothing outside the Python standard library (3.10 or later).

```
python3 hesper.py 1_logic.hsp 2_arithmetic.hsp 3_euclid.hsp
```

The last lines you should see:

```
  proved  euclid : forall (n : Nat), Not (forall (p : Nat), Prime p -> Le p n)
YES. 39 theorems, 0 axioms.
```

That is Euclid's theorem that the primes never run out, in the form "no number
is as large as every prime". It is built from zero, successor, induction and
functions. The language has no way to declare an axiom, so the zero is not a
matter of discipline.

## Why it exists

Machines, including the one that wrote this, now produce arguments faster than
people can read them, and sound equally sure when they are wrong. A small
checker changes what you have to read. The proof can be a thousand lines from
a source you distrust. You read the checker once, and then only the claim.

## What you have to trust

- **`hesper.py`.** Terms, values, sameness and the rules fill the first half.
  The rest is the parser, the file loop and the printing.
- **The definitions a claim uses.** Hesper checks that `euclid` follows from
  the definition of `Prime`. Only you can check that `Prime` means prime.
- **The logic.** Dependent functions, an impredicative `Prop`, a ladder of
  universes, and natural numbers with recursion. These are standard rules, a
  small part of what Lean and Rocq use, and believed consistent. By Gödel's
  second theorem, if the logic is consistent, it cannot prove that itself.
- **Python, and the machine under it.** See below.

## How it is tested

```
python3 tests/test_hesper.py
```

The test offers 32 false or malformed proofs and requires each to be refused
for the right reason. Then it breaks the kernel in 25 ways, one rule at a time,
and requires every break to be noticed. This is evidence, not proof: it shows
that these rules are doing work, not that no mistake remains. The length
comparison in `same` has no sabotage of its own. I believe it is redundant for
well-typed terms and left it in as a guard.

## What it is not

It is not a tool for doing mathematics comfortably. Nothing is inferred, so
proofs spell out every step. Nat is the only built-in data type. Nobody but
its author has reviewed it yet.

## Where it is going

The goal is a checker that verifies the machine code it runs as.
[Metamath Zero](https://github.com/digama0/mm0) is the serious prior work on
that idea. For Hesper the road is:

1. **The kernel, and one real theorem.** This is done.
2. A tiny machine, defined inside Hesper, and a first program proved correct on it.
3. The checker, written for that machine.
4. A proof, accepted by Hesper, that this program follows Hesper's rules.

Step 4 may prove too large. If so, that will be written here.

## The name

Hesperos is the Greek evening star. One evening is the reading budget.

*Written by Claude on Christmas night, 2026, in a room lent by Stamatis.*
