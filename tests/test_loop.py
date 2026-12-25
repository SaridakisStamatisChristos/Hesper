"""Attacks on the second half: the machine, its program, and the closed loop.

1. The program Hesper reasons about is the program the C machine runs.
2. The C machine agrees with a plain Python reading of the instruction list,
   on random programs.
3. The checker refuses a false claim offered with a perfectly good certificate,
   and never reaches an unreachable claim on random certificates.
4. Every check in the machine code matters: with any one of them switched off,
   Hesper no longer accepts the soundness proof. For one of them, a forged
   certificate shows the lie that would get through.
"""
import pathlib, random, re, subprocess, sys, tempfile, threading
from array import array

HERE = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(HERE))
import assemble, hesper, scribe, table

FILES = [str(HERE / f) for f in ("1_logic.hsp", "2_arithmetic.hsp", "3_euclid.hsp")]
WORK = pathlib.Path(tempfile.mkdtemp())
MACHINE = str(HERE / "build/machine")
ASM = (HERE / "checker.asm").read_text()
PROGRAM, NAMES, LABELS = assemble.assemble(ASM)
IMAGE = assemble.build(ASM)[1]

def run(program, table_text, cert):
    (WORK / "p").write_text(program)
    (WORK / "t").write_text(table_text)
    with open(WORK / "c", "wb") as f:
        array("I", cert).tofile(f)
    r = subprocess.run([MACHINE, WORK / "p", WORK / "t", WORK / "c"], capture_output=True, text=True, timeout=60)
    assert r.returncode in (0, 1), r
    word, steps = re.match(r"(\w+) after (\d+)", r.stdout).groups()
    return word == "ACCEPTED", int(steps)

def simulate(program, columns, cert, limit):
    """The instruction list of 4_machine.hsp, read into Python afresh."""
    M = {}
    for b, column in enumerate([cert] + columns, start=1):
        M.update({(b, i): x for i, x in enumerate(column)})
    pc, reg = 0, lambda r: M.get((0, r), 0)
    for steps in range(limit):
        if pc >= len(program):
            return False, steps
        op, a, b, c = program[pc]
        pc += 1
        if op == 0: return False, steps
        elif op == 1: return True, steps
        elif op == 2:
            if b == 1 and reg(c) >= len(cert): return False, steps
            M[0, a] = M.get((b, reg(c)), 0)
        elif op == 3: M[a, reg(b)] = reg(c)
        elif op == 4: M[0, a] = reg(a) + 1
        elif op == 5: M[0, a] = max(reg(a) - 1, 0)
        elif op == 6: pc = pc if reg(a) else b
        elif op == 7: pc = a
        elif op == 8: pc = pc if reg(a) < reg(b) else c
        elif op == 9: pc = pc if reg(a) == reg(b) else c
    return None, limit

def rows(columns):
    return "".join(f"{len(c)} {' '.join(map(str, c))}\n" for c in columns)

def as_text(program):
    return "".join("%d %d %d %d\n" % tuple(r) for r in program)

# A toy: the leaf 7 is derivable; if the leaf 8 is derivable, the claim holds.
TOY = [[0, 2], [1, 4, 1, 3, 5], [0, 0, 1, 1, 0], [7, 0, 8, 0, 0], [0] * 5]

def same_program():
    text = (HERE / "5_program.hsp").read_text()
    inside = [tuple(int(x) for x in m) for m in
              re.findall(r"line \(ins d(\d+) d(\d+) d(\d+) d(\d+)\)", text)]
    assert inside == PROGRAM and assemble.build(ASM)[0] == text
    return f"{len(inside)} instructions, the same in both places"

def agree():
    rng, tried, accepted = random.Random(1), 0, 0
    while tried < 1500:
        size = rng.randint(3, 25)
        program = [(rng.choice([1] + list(range(2, 10)) * 3), rng.randint(0, 6), rng.randint(0, 6), rng.randint(0, 6))
                   for _ in range(size)]
        columns = [[rng.randint(0, 6) for _ in range(rng.randint(1, 6))] for _ in range(5)]
        cert = [rng.randint(0, 6) for _ in range(rng.randint(1, 30))]
        # writing to the certificate bank would lengthen it in only one of the two
        program = [(2, 0, 2, 0) if r[0] == 3 and r[1] == 1 else r for r in program]
        want = simulate(program, columns, cert, 3000)
        if want[0] is None:
            continue
        got = run(as_text(program), rows(columns), cert)
        assert got == want, (program, columns, cert, got, want)
        tried += 1
        accepted += want[0]
    return f"{tried} random programs agree, {accepted} of them accepting"

def lies():
    plan, cert = scribe.write(FILES, log=lambda _: None)
    assert run(IMAGE, plan.text(), cert)[0]
    # Ask for one more statement, False, which nobody has proved.
    symbols, rules = table.read_rules((HERE / "rules.txt").read_text())
    names = table.Translator(symbols)
    stated = [A for f in FILES for kind, _, A, _ in names.file(pathlib.Path(f).read_text()) if kind == "theorem"]
    assert table.Table(symbols, rules, stated).text() == plan.text()
    assert not run(IMAGE, table.Table(symbols, rules, stated + [names.globals["False"]]).text(), cert)[0]
    assert not run(IMAGE, table.Table(symbols, rules, [names.globals["False"]]).text(), cert)[0]
    rng = random.Random(2)
    for _ in range(3000):
        c = []
        for _ in range(rng.randint(1, 12)):
            kind = rng.randint(0, 2)
            c += [kind, rng.randint(0, 3), rng.choice([0, 1, 2, 7, 8])] if kind < 2 else [2, rng.randint(0, 2)]
        assert not run(IMAGE, rows(TOY), c)[0], c
    return "good certificate, false claim: refused. 3000 random certificates: refused"

def forgery():
    lie = [0, 0, 8, 1, 1, 1, 2, 1]          # "leaf 8" in slot 1, then straight to the claim
    assert not run(IMAGE, rows(TOY), lie)[0]
    broken = list(PROGRAM)
    at = LABELS["proven"] + 1
    broken[at] = (assemble.OPS.index("JMP"), at + 1, 0, 0)
    assert run(as_text(broken), rows(TOY), lie)[0]
    return "without `JZ B stop` at proven, an unproved premise gets through; with it, refused"

def guards():
    scope = hesper.START
    for f in FILES + [str(HERE / "4_machine.hsp")]:
        scope = hesper.check_source(pathlib.Path(f).read_text(), scope)
    proof = (HERE / "6_sound.hsp").read_text()
    stop, sort, out = LABELS["stop"], LABELS["sort"], []
    for at, row in enumerate(PROGRAM):
        checks = (row[0] in (8, 9) and row[3] == stop) or (row[0] == 6 and row[2] == stop) \
            or at == LABELS["leaf"] + 1
        if not checks:
            continue
        broken = list(PROGRAM)
        # Switched off: go on whatever the answer is.
        on = LABELS["leaf2"] if at == LABELS["leaf"] + 1 else at + 1
        broken[at] = (assemble.OPS.index("JMP"), on, 0, 0)
        try:
            hesper.check_source(proof, hesper.check_source(
                assemble.as_hesper(broken, NAMES, LABELS), scope))
        except hesper.Reject as e:
            out.append(f"\n      {at:2} {NAMES[at]:14} off: refused at {str(e).split(':')[0]}")
        else:
            raise AssertionError(f"nobody noticed: {at} {NAMES[at]}")
    return f"{len(out)} checks" + "".join(out)

def main():
    for test in (same_program, agree, lies, forgery, guards):
        print(f"  ok  {test.__name__}: {test()}", flush=True)

if __name__ == "__main__":
    done = []
    sys.setrecursionlimit(1_000_000)
    threading.stack_size(1 << 30)
    t = threading.Thread(target=lambda: (main(), done.append(1)))
    t.start()
    t.join()
    sys.exit(0 if done else 1)
