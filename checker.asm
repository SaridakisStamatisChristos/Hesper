; The checker, in machine code. It knows nothing about logic. It is given a
; table of rules and a certificate, and reaches ACCEPT only when the rules
; have led to the claim.
;
; The certificate is a list of three commands:
;   0 a b   make a new cell: the leaf b when a is 0, else the pair (a-1, b)
;   1 k v   point slot k at cell v
;   2 r     apply rule r to what the slots now hold
;
; A rule is a list of demands on the slots, one per row of the table:
;   1 k n     slot k holds the leaf n
;   2 k a b   slot k holds the pair of slots a and b
;   3 k       slot k is already proven
;   4 k       then slot k is proven (this ends the rule)
;   5         then the claim holds
;
; Cells never point forward, so each one stands for one finite tree.

start:  INC   N                 ; cell 0 is the leaf 0
main:   LOAD  C CERT P          ; which command?
        INC   P
        JZ    C cell
        DEC   C
        JZ    C slot
        DEC   C
        JZ    C rule
        STOP

cell:   LOAD  A CERT P
        INC   P
        LOAD  B CERT P
        INC   P
        JZ    A store           ; a leaf needs no care
        DEC   A
        LT    A N stop          ; both halves of a pair must already exist
        LT    B N stop
        INC   A
store:  STORE FST N A
        STORE SND N B
        INC   N
        JMP   main

slot:   LOAD  A CERT P
        INC   P
        LOAD  B CERT P
        INC   P
        LT    B N stop
        STORE SLOT A B
        JMP   main

rule:   LOAD  A CERT P
        INC   P
        LOAD  Q START A
row:    LOAD  C OP Q            ; which demand?
        LOAD  A K Q
        LOAD  A SLOT A          ; the cell it is about
sort:   JZ    C stop
        DEC   C
        JZ    C leaf
        DEC   C
        JZ    C pair
        DEC   C
        JZ    C proven
        DEC   C
        JZ    C prove
        DEC   C
        JZ    C claim
        STOP

leaf:   LOAD  B FST A
        JZ    B leaf2
stop:   STOP
leaf2:  LOAD  B SND A
        LOAD  C KA Q
        EQ    B C stop
        INC   Q
        JMP   row

pair:   LOAD  B FST A
        LOAD  C KA Q
        LOAD  C SLOT C
        INC   C
        EQ    B C stop
        LOAD  B SND A
        LOAD  C KB Q
        LOAD  C SLOT C
        EQ    B C stop
        INC   Q
        JMP   row

proven: LOAD  B PROVEN A
        JZ    B stop
        INC   Q
        JMP   row

prove:  INC   C
        STORE PROVEN A C
        JMP   main

claim:  ACCEPT
