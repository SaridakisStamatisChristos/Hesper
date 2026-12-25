PYTHON ?= python3
CC ?= cc
PROOFS = 1_logic.hsp 2_arithmetic.hsp 3_euclid.hsp 4_machine.hsp 5_program.hsp 6_sound.hsp 7_alive.hsp

all: check loop

# Hesper, the Python file, checks every proof. About half a minute.
check: build/program.txt
	$(PYTHON) hesper.py $(PROOFS)

# The machine checks the same proofs, one of which is about the machine.
loop: build/machine build/certificate.bin
	build/machine build/program.txt build/table.txt build/certificate.bin

test: build/machine
	$(PYTHON) tests/test_hesper.py
	$(PYTHON) tests/test_loop.py

# This writes 5_program.hsp as well.
build/program.txt: checker.asm assemble.py
	$(PYTHON) assemble.py

build/machine: machine.c build/program.txt
	$(CC) -O2 -Wall -Wextra -o $@ machine.c

build/certificate.bin: build/program.txt $(PROOFS) rules.txt table.py scribe.py hesper.py
	$(PYTHON) scribe.py $(PROOFS)

# A second opinion, if you have Coq. About two minutes.
coq:
	sh coq/test.sh

clean:
	rm -rf build

.PHONY: all check loop test coq clean
