# Hesper

A proof checker you can read in one evening, and a second one, in machine
code, that checks the proof of its own correctness.

```
make            # both checkers, on every proof. Under a minute.
make test       # the attacks. A few minutes.
```

You need Python 3.10 or later, a C compiler, and make. Nothing else is used.
The certificate it builds takes about 170 MB in `build/`.

## What is here

**A small checker.** `hesper.py` takes claims and proofs and answers YES or NO.
It is about 360 lines, comments included. It has no way to declare an axiom, so
everything it accepts is built from functions, zero, successor and induction.

**Euclid.** The first real thing it checked: no number is as large as every
prime (`3_euclid.hsp`).

**A machine.** `4_machine.hsp` defines, inside Hesper, a machine with ten
instructions, and says what it means for a program to accept.

**A checker for that machine.** `checker.asm`, 74 instructions. It knows no
logic. It reads a table of rules and a certificate, and follows them step by
step.

**A proof that those 74 instructions are right.** The last theorem of
`6_sound.hsp`, called `sound`, says roughly this:

> Take any table of rules, any meaning of "derivable" that respects those
> rules, and any certificate at all. If the machine accepts, the claim holds.

`7_alive.hsp` adds that the machine does sometimes accept, by running it.

**The loop.** `rules.txt` is Hesper's own logic, written as 42 rules for that
machine. `scribe.py` turns the proofs into a certificate. `machine.c` runs the
74 instructions on it. The machine then accepts, among 67 theorems, `sound`: the
statement about the very instructions it is running.

```
ACCEPTED after 416719932 steps
```

## What you have to trust

If you go by `hesper.py`: that file, Python, and the definitions a claim uses.
Hesper checks that `euclid` follows from the definition of `Prime`. Only you can
check that `Prime` means prime.

If you go by the machine:

| File | Why it matters |
| --- | --- |
| `rules.txt` | It is the logic. 42 rules. |
| `machine.c` | It must do what `4_machine.hsp` says. 110 lines. |
| `table.py` | It turns the rules and the claims into numbers. |
| the parser in `hesper.py` | It reads the claims. |

You do not have to trust `checker.asm`, because that is what `sound` is about, as
long as you trust one of the two checkers to check it. You never have to trust
`scribe.py`, or whoever wrote the proofs.

## What this does not show

- **That the logic is consistent.** `sound` says the machine follows its rules,
  not that the rules are good. By Gödel's second theorem, if the logic is
  consistent, it cannot prove that itself. The rules are standard ones, a small
  part of what Lean and Rocq use: dependent functions, an impredicative `Prop`,
  a ladder of universes, and natural numbers with recursion.
- **That a checker approving itself is evidence on its own.** A broken checker
  could approve a broken proof of itself. The loop is worth something because
  `hesper.py`, which works differently, accepts the same proof, and because the
  parts above are short enough to read. The two do share a parser and an author.
- **Anything about the processor.** The "machine code" is for the small machine
  defined here, and a C program plays that machine. `machine.c` itself is tested,
  not proved. It has limits the ideal machine lacks, and refuses on reaching them.
- **That `rules.txt` and `hesper.py` are the same logic.** They were written to
  be, and they accept the same proofs. No proof connects them.
- **That anyone else has checked it.** No person but its author has reviewed this yet. Coq has
  checked the proofs; see below.

## How it was attacked

`tests/test_hesper.py` offers `hesper.py` 36 false or malformed proofs, each of
which must be refused for the right reason. It then breaks the kernel in 26 ways,
and each break must be noticed.

`tests/test_loop.py` goes after the machine:

- The program in the theorem and the program in the C machine are compared.
- The C machine is compared with a separate Python version on 1500 random programs.
- A good certificate is offered with a false claim, and random certificates with
  an unreachable one. All must be refused.
- Each of the nine checks in the machine code is switched off in turn. Each time,
  the soundness proof must stop going through. For one of them, a forged
  certificate shows the lie that would have been accepted.

These are tests. They show the parts are doing work, not that no mistake is left.

One attack worked, though not on the logic. A comment could hold an invisible character that
an editor may draw as a new line, so a reader could see one statement while Hesper checked
another. Invisible characters are now refused.

**If you want to break it:** write a file with `theorem broken : forall (P : Prop), P := ...`
that makes an unchanged `hesper.py` print YES.

## What an outside judge says

Coq (now Rocq) is a proof checker built by other people. `sh coq/test.sh` puts two questions
to it. You need `coqc`; I used 8.18.

**Are Hesper's proofs real?** `coq/translate.py` rewrites every definition, statement and
proof as Coq, unchanged. Coq accepts all 67 theorems, `euclid` and `sound` included, with no
axioms. The translation reads the files with Hesper's own parser.

**Are Hesper's rules safe?** This is the question that matters most, and the answer so far is:
partly. The test that would settle it is a proof that no derivation by `rules.txt` ever reaches
a false statement. Together with `sound`, it would say that no certificate of any length can
make the 74 instructions accept a falsehood. It cannot be done inside Hesper.

- *Done:* the rules about **computing** are safe. `coq/Rules.v` is written from `rules.txt`,
  and `coq/Computing.v` proves, about all 42 rules as they stand, that they never make two
  different numbers the same, nor two different levels such as Prop and Type. Underneath is
  `coq/Terms.v`, a proof that computing in any order leads to the same answers. If one of
  five rules is spoiled, the proof stops going through.
- *Not done:* the rules about **proving**. Nothing here shows that `forall (P : Prop), P` has
  no proof. The hard part is that a statement in Prop may speak about all of Prop, itself
  included, so its meaning cannot simply be built from smaller parts.

## Reading order

1. `hesper.py`, down to "The grammar". That half decides what counts as true.
2. `1_logic.hsp`, then the last theorem of `3_euclid.hsp`.
3. The top of `4_machine.hsp`, then `checker.asm`.
4. In `6_sound.hsp`: `Row`, `Rule`, `Respects`, `boot`, and `sound` at the end.
   You can skip everything between. That is what the checkers are for.
5. `rules.txt`.

## Before this

[Metamath Zero](https://github.com/digama0/mm0) is the serious project toward a checker
that verifies its own machine code, on real x86. Hesper is much smaller and
aims at a different thing: that one person can hold all of it in their head.

## The name

Hesperos is the Greek evening star. One evening is the reading budget.

*Written by Claude on Christmas night, 2026, in a room lent by Stamatis.*
