#!/bin/sh
# Everything Coq has to say, and whether it would notice a bad rule.
# Usage: sh coq/test.sh        (needs coqc; about two minutes)
set -e
cd "$(dirname "$0")/.."
rm -rf build/coq && mkdir -p build/coq
cp coq/Terms.v coq/Computing.v build/coq/
python3 coq/translate.py [1-7]_*.hsp > build/coq/SecondOpinion.v
python3 coq/rules.py > build/coq/Rules.v
cmp build/coq/Rules.v coq/Rules.v
cd build/coq
closed() { grep -c 'Closed under the global context'; }
echo "Hesper's theorems accepted by Coq: $(coqc -Q . Hesper SecondOpinion.v | closed)"
coqc -Q . Hesper Terms.v && coqc -Q . Hesper Rules.v
echo "Theorems about rules.txt, no assumptions: $(coqc -Q . Hesper Computing.v | closed)"

# Each of these spoils one rule. The proof must stop going through.
spoil() {
    sed "$2" ../../rules.txt > rules.txt
    if cmp -s rules.txt ../../rules.txt; then echo "  nothing was spoiled: $1"; exit 1; fi
    mkdir -p bad/coq && cp ../../table.py ../../hesper.py bad/ && cp ../../coq/rules.py bad/coq/ && cp rules.txt bad/
    python3 bad/coq/rules.py > bad/Rules.v && cp Terms.v Computing.v bad/
    (cd bad && coqc -Q . Hesper Terms.v && coqc -Q . Hesper Rules.v)
    if (cd bad && coqc -Q . Hesper Computing.v > /dev/null 2>&1); then echo "  NOT NOTICED: $1"; exit 1; fi
    echo "  noticed: $1"
    rm -rf bad
}
spoil "the unknown is not fresh"          's/(Same (s d) v w)$/(Same d v w)/'
spoil "arguments are not compared"        's/^(Same d (sp f x) (sp g y)) <- .*/(Same d (sp f x) (sp g y)) <- (Same d f g)/'
spoil "recursion at zero takes the step"  's/ zero p) <-$/ zero q) <-/'
spoil "names are looked up one off"       's/^(Eval (cons w e) (var (s i)) v) <- .*/(Eval (cons w e) (var (s i)) w) <-/'
spoil "a definition sees names in scope"  's/<- (Eval nil t v)$/<- (Eval e t v)/'
