(* Written by coq/rules.py from rules.txt. Do not edit. *)
From Hesper Require Import Terms.

Notation "a & b" := (pair a b) (at level 60, right associativity).
Notation "'#z'" := (leaf 0).
Notation "'#s'" := (leaf 1).
Notation "'#nil'" := (leaf 2).
Notation "'#cons'" := (leaf 3).
Notation "'#ctx'" := (leaf 4).
Notation "'#sort'" := (leaf 5).
Notation "'#nat'" := (leaf 6).
Notation "'#zero'" := (leaf 7).
Notation "'#succ'" := (leaf 8).
Notation "'#rec'" := (leaf 9).
Notation "'#pi'" := (leaf 10).
Notation "'#lam'" := (leaf 11).
Notation "'#app'" := (leaf 12).
Notation "'#var'" := (leaf 13).
Notation "'#def'" := (leaf 14).
Notation "'#thm'" := (leaf 15).
Notation "'#vlam'" := (leaf 16).
Notation "'#vpi'" := (leaf 17).
Notation "'#sp'" := (leaf 18).
Notation "'#gen'" := (leaf 19).
Notation "'#Eval'" := (leaf 20).
Notation "'#Apply'" := (leaf 21).
Notation "'#Same'" := (leaf 22).
Notation "'#Max'" := (leaf 23).
Notation "'#Imax'" := (leaf 24).
Notation "'#Look'" := (leaf 25).
Notation "'#RecType'" := (leaf 26).
Notation "'#Infer'" := (leaf 27).
Notation "'#Check'" := (leaf 28).
Notation "'#Def'" := (leaf 29).
Notation "'#Thm'" := (leaf 30).

Inductive Derivable : tree -> Prop :=
| rule0 : forall e_ l_,
    Derivable (#Eval & (e_ & ((#sort & l_) & (#sort & l_))))
| rule1 : forall e_,
    Derivable (#Eval & (e_ & (#nat & #nat)))
| rule2 : forall e_,
    Derivable (#Eval & (e_ & (#zero & #zero)))
| rule3 : forall e_,
    Derivable (#Eval & (e_ & (#succ & #succ)))
| rule4 : forall e_ l_,
    Derivable (#Eval & (e_ & ((#rec & l_) & (#rec & l_))))
| rule5 : forall e_ A_,
    Derivable (#Eval & (e_ & ((#thm & A_) & (#thm & A_))))
| rule6 : forall e_ A_ t_ v_,
    Derivable (#Eval & (#nil & (t_ & v_))) ->
    Derivable (#Eval & (e_ & ((#def & (A_ & t_)) & v_)))
| rule7 : forall v_ e_,
    Derivable (#Eval & ((#cons & (v_ & e_)) & ((#var & #z) & v_)))
| rule8 : forall w_ e_ i_ v_,
    Derivable (#Eval & (e_ & ((#var & i_) & v_))) ->
    Derivable (#Eval & ((#cons & (w_ & e_)) & ((#var & (#s & i_)) & v_)))
| rule9 : forall e_ A_ B_ a_,
    Derivable (#Eval & (e_ & (A_ & a_))) ->
    Derivable (#Eval & (e_ & ((#pi & (A_ & B_)) & (#vpi & (a_ & (e_ & B_))))))
| rule10 : forall e_ b_,
    Derivable (#Eval & (e_ & ((#lam & b_) & (#vlam & (e_ & b_)))))
| rule11 : forall e_ f_ x_ v_ g_ y_,
    Derivable (#Eval & (e_ & (f_ & g_))) ->
    Derivable (#Eval & (e_ & (x_ & y_))) ->
    Derivable (#Apply & (g_ & (y_ & v_))) ->
    Derivable (#Eval & (e_ & ((#app & (f_ & x_)) & v_)))
| rule12 : forall e_ b_ x_ v_,
    Derivable (#Eval & ((#cons & (x_ & e_)) & (b_ & v_))) ->
    Derivable (#Apply & ((#vlam & (e_ & b_)) & (x_ & v_)))
| rule13 : forall l_ P_ p_ q_,
    Derivable (#Apply & ((#sp & ((#sp & ((#sp & ((#rec & l_) & P_)) & p_)) & q_)) & (#zero & p_)))
| rule14 : forall l_ P_ p_ q_ n_ v_ r_ h_,
    Derivable (#Apply & ((#sp & ((#sp & ((#sp & ((#rec & l_) & P_)) & p_)) & q_)) & (n_ & r_))) ->
    Derivable (#Apply & (q_ & (n_ & h_))) ->
    Derivable (#Apply & (h_ & (r_ & v_))) ->
    Derivable (#Apply & ((#sp & ((#sp & ((#sp & ((#rec & l_) & P_)) & p_)) & q_)) & ((#sp & (#succ & n_)) & v_)))
| rule15 : forall f_ x_,
    Derivable (#Apply & (f_ & (x_ & (#sp & (f_ & x_)))))
| rule16 : forall d_ x_,
    Derivable (#Same & (d_ & (x_ & x_)))
| rule17 : forall d_ f_ x_ g_ y_,
    Derivable (#Same & (d_ & (f_ & g_))) ->
    Derivable (#Same & (d_ & (x_ & y_))) ->
    Derivable (#Same & (d_ & ((#sp & (f_ & x_)) & (#sp & (g_ & y_)))))
| rule18 : forall d_ a_ e_ B_ b_ f_ C_ v_ w_,
    Derivable (#Same & (d_ & (a_ & b_))) ->
    Derivable (#Eval & ((#cons & ((#gen & d_) & e_)) & (B_ & v_))) ->
    Derivable (#Eval & ((#cons & ((#gen & d_) & f_)) & (C_ & w_))) ->
    Derivable (#Same & ((#s & d_) & (v_ & w_))) ->
    Derivable (#Same & (d_ & ((#vpi & (a_ & (e_ & B_))) & (#vpi & (b_ & (f_ & C_))))))
| rule19 : forall d_ f_ g_ v_ w_,
    Derivable (#Apply & (f_ & ((#gen & d_) & v_))) ->
    Derivable (#Apply & (g_ & ((#gen & d_) & w_))) ->
    Derivable (#Same & ((#s & d_) & (v_ & w_))) ->
    Derivable (#Same & (d_ & (f_ & g_)))
| rule20 : forall j_,
    Derivable (#Max & (#z & (j_ & j_)))
| rule21 : forall i_,
    Derivable (#Max & (i_ & (#z & i_)))
| rule22 : forall i_ j_ k_,
    Derivable (#Max & (i_ & (j_ & k_))) ->
    Derivable (#Max & ((#s & i_) & ((#s & j_) & (#s & k_))))
| rule23 : forall i_,
    Derivable (#Imax & (i_ & (#z & #z)))
| rule24 : forall i_ j_ k_,
    Derivable (#Max & (i_ & ((#s & j_) & k_))) ->
    Derivable (#Imax & (i_ & ((#s & j_) & k_)))
| rule25 : forall a_ g_,
    Derivable (#Look & ((#cons & (a_ & g_)) & (#z & a_)))
| rule26 : forall b_ g_ i_ a_,
    Derivable (#Look & (g_ & (i_ & a_))) ->
    Derivable (#Look & ((#cons & (b_ & g_)) & ((#s & i_) & a_)))
| rule27 : forall l_ v_,
    Derivable (#Eval & (#nil & ((#pi & ((#pi & (#nat & (#sort & l_))) & (#pi & ((#app & ((#var & #z) & #zero)) & (#pi & ((#pi & (#nat & (#pi & ((#app & ((#var & (#s & (#s & #z))) & (#var & #z))) & (#app & ((#var & (#s & (#s & (#s & #z)))) & (#app & (#succ & (#var & (#s & #z)))))))))) & (#pi & (#nat & (#app & ((#var & (#s & (#s & (#s & #z)))) & (#var & #z))))))))))) & v_))) ->
    Derivable (#RecType & (l_ & v_))
| rule28 : forall c_ l_,
    Derivable (#Infer & (c_ & ((#sort & l_) & (#sort & (#s & l_)))))
| rule29 : forall c_,
    Derivable (#Infer & (c_ & (#nat & (#sort & (#s & #z)))))
| rule30 : forall c_,
    Derivable (#Infer & (c_ & (#zero & #nat)))
| rule31 : forall c_,
    Derivable (#Infer & (c_ & (#succ & (#vpi & (#nat & (#nil & #nat))))))
| rule32 : forall c_ l_ v_,
    Derivable (#RecType & (l_ & v_)) ->
    Derivable (#Infer & (c_ & ((#rec & l_) & v_)))
| rule33 : forall c_ A_ t_ a_,
    Derivable (#Def & (A_ & (t_ & a_))) ->
    Derivable (#Infer & (c_ & ((#def & (A_ & t_)) & a_)))
| rule34 : forall c_ A_ a_,
    Derivable (#Thm & (A_ & a_)) ->
    Derivable (#Infer & (c_ & ((#thm & A_) & a_)))
| rule35 : forall g_ e_ d_ i_ a_,
    Derivable (#Look & (g_ & (i_ & a_))) ->
    Derivable (#Infer & ((#ctx & (g_ & (e_ & d_))) & ((#var & i_) & a_)))
| rule36 : forall g_ e_ d_ A_ B_ k_ i_ a_ j_,
    Derivable (#Infer & ((#ctx & (g_ & (e_ & d_))) & (A_ & (#sort & i_)))) ->
    Derivable (#Eval & (e_ & (A_ & a_))) ->
    Derivable (#Infer & ((#ctx & ((#cons & (a_ & g_)) & ((#cons & ((#gen & d_) & e_)) & (#s & d_)))) & (B_ & (#sort & j_)))) ->
    Derivable (#Imax & (i_ & (j_ & k_))) ->
    Derivable (#Infer & ((#ctx & (g_ & (e_ & d_))) & ((#pi & (A_ & B_)) & (#sort & k_))))
| rule37 : forall g_ e_ d_ f_ x_ b_ a_ h_ B_ v_,
    Derivable (#Infer & ((#ctx & (g_ & (e_ & d_))) & (f_ & (#vpi & (a_ & (h_ & B_)))))) ->
    Derivable (#Check & ((#ctx & (g_ & (e_ & d_))) & (x_ & a_))) ->
    Derivable (#Eval & (e_ & (x_ & v_))) ->
    Derivable (#Eval & ((#cons & (v_ & h_)) & (B_ & b_))) ->
    Derivable (#Infer & ((#ctx & (g_ & (e_ & d_))) & ((#app & (f_ & x_)) & b_)))
| rule38 : forall g_ e_ d_ t_ a_ h_ B_ b_,
    Derivable (#Eval & ((#cons & ((#gen & d_) & h_)) & (B_ & b_))) ->
    Derivable (#Check & ((#ctx & ((#cons & (a_ & g_)) & ((#cons & ((#gen & d_) & e_)) & (#s & d_)))) & (t_ & b_))) ->
    Derivable (#Check & ((#ctx & (g_ & (e_ & d_))) & ((#lam & t_) & (#vpi & (a_ & (h_ & B_))))))
| rule39 : forall g_ e_ d_ t_ a_ b_,
    Derivable (#Infer & ((#ctx & (g_ & (e_ & d_))) & (t_ & b_))) ->
    Derivable (#Same & (d_ & (b_ & a_))) ->
    Derivable (#Check & ((#ctx & (g_ & (e_ & d_))) & (t_ & a_)))
| rule40 : forall A_ t_ a_ l_,
    Derivable (#Infer & ((#ctx & (#nil & (#nil & #z))) & (A_ & (#sort & l_)))) ->
    Derivable (#Eval & (#nil & (A_ & a_))) ->
    Derivable (#Check & ((#ctx & (#nil & (#nil & #z))) & (t_ & a_))) ->
    Derivable (#Def & (A_ & (t_ & a_)))
| rule41 : forall A_ a_ t_,
    Derivable (#Infer & ((#ctx & (#nil & (#nil & #z))) & (A_ & (#sort & #z)))) ->
    Derivable (#Eval & (#nil & (A_ & a_))) ->
    Derivable (#Check & ((#ctx & (#nil & (#nil & #z))) & (t_ & a_))) ->
    Derivable (#Thm & (A_ & a_))
.
