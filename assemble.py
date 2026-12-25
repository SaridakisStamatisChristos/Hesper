"""Turn checker.asm into numbers, once for Hesper and once for the C machine.

    python3 assemble.py            writes 5_program.hsp and build/program.txt
"""
import pathlib, re

OPS = ["STOP", "ACCEPT", "LOAD", "STORE", "INC", "DEC", "JZ", "JMP", "LT", "EQ"]
REGISTERS = ["P", "N", "Q", "C", "A", "B"]
BANKS = ["REG", "CERT", "START", "OP", "K", "KA", "KB", "FST", "SND", "SLOT", "PROVEN"]
# What each operand is: r register, b bank, t target
SHAPE = {"STOP": "", "ACCEPT": "", "LOAD": "rbr", "STORE": "brr", "INC": "r",
         "DEC": "r", "JZ": "rt", "JMP": "t", "LT": "rrt", "EQ": "rrt"}

def assemble(text):
    """Returns ([(op, a, b, c)], [readable line], {label: address})."""
    lines, labels = [], {}
    for raw in text.splitlines():
        code = raw.split(";")[0]
        m = re.match(r"(\w+):", code)
        if m:
            labels[m[1]] = len(lines)
            code = code[m.end():]
        if code.split():
            lines.append(code.split())
    out = []
    for op, *args in lines:
        assert len(args) == len(SHAPE[op]), (op, args)
        find = {"r": REGISTERS.index, "b": BANKS.index, "t": labels.__getitem__}
        nums = [find[s](a) for s, a in zip(SHAPE[op], args)]
        out.append((OPS.index(op), *nums, *[0] * (3 - len(nums))))
    return out, [" ".join(l) for l in lines], labels

def as_hesper(program, names, labels):
    s = "-- Written by assemble.py from checker.asm. Do not edit.\n\n"
    for label, at in labels.items():
        s += f"def at_{label} : Nat := d{at}\n"
    s += "\ndef program : Code :=\n"
    for i, (row, name) in enumerate(zip(program, names)):
        s += "  line (ins " + " ".join(f"d{x}" for x in row) + ") ("
        s += f"  -- {i}  {name}\n"
    return s + "  (fun _ _ => zero)" + ")" * len(program) + "\n"

def build(text):
    program, names, labels = assemble(text)
    return as_hesper(program, names, labels), "".join("%d %d %d %d\n" % r for r in program)

if __name__ == "__main__":
    here = pathlib.Path(__file__).resolve().parent
    hsp, image = build((here / "checker.asm").read_text())
    (here / "5_program.hsp").write_text(hsp)
    (here / "build").mkdir(exist_ok=True)
    (here / "build/program.txt").write_text(image)
    print(f"{image.count(chr(10))} instructions")
