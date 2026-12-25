(* First camp: computing never turns one number into another.

   Every tree of rules.txt is given a meaning as a term of Terms.v. Then each of the
   42 rules is shown to respect it, so whatever is derivable is true there. *)

From Coq Require Import Arith Lia.
From Hesper Require Import Terms Rules.

(* ---- Terms that do not mention a constant, and replacing a constant ---- *)
Fixpoint free g t : Prop := match t with
  | var _ => True | cst c => c <> g | app f a => free g f /\ free g a
  | lam b => free g b | rc p q n => free g p /\ free g q /\ free g n end.
Lemma free_ren g t : forall r, free g t -> free g (ren r t).
Proof. induction t; simpl; intuition. Qed.
Lemma free_sub g t : forall s, (forall n, free g (s n)) -> free g t -> free g (sub s t).
Proof. induction t; simpl; intuition. apply IHt; auto. intros [|n]; simpl; auto. now apply free_ren. Qed.

Fixpoint swap (h : tree -> tm) t := match t with
  | var n => var n | cst c => h c | app f a => app (swap h f) (swap h a)
  | lam b => lam (swap (fun c => ren S (h c)) b) | rc p q n => rc (swap h p) (swap h q) (swap h n) end.
Lemma swap_ext t : forall h k, (forall c, h c = k c) -> swap h t = swap k t.
Proof. induction t; intros; simpl; f_equal; auto. apply IHt. intros. now rewrite H. Qed.
Lemma swap_ren t : forall h r, swap (fun c => ren r (h c)) (ren r t) = ren r (swap h t).
Proof. induction t; intros; simpl; f_equal; auto.
  rewrite <- IHt. apply swap_ext. intros. rewrite !ren_ren. now apply ren_ext. Qed.
Lemma swap_sub t : forall h h1 s, (forall c, sub (fun n => swap h (s n)) (h1 c) = h c) ->
  swap h (sub s t) = sub (fun n => swap h (s n)) (swap h1 t).
Proof.
  induction t; intros h h1 s H; simpl; f_equal; auto.
  erewrite IHt.
  - apply sub_ext. intros [|n]; simpl; auto. apply swap_ren.
  - intros c. simpl. rewrite <- H, sub_ren, ren_sub. apply sub_ext. intros n. simpl. apply swap_ren.
Qed.
Lemma swap_id t : forall g h, free g t -> (forall c, c <> g -> h c = cst c) -> swap h t = t.
Proof. induction t; intros g h F H; simpl in *; f_equal; intuition eauto.
  eapply IHt; eauto. intros. simpl. now rewrite H. Qed.

Notation Z := (cst #zero).
Notation "t == u" := (conv #zero #succ t u) (at level 70).
#[local] Hint Constructors conv : core.

Lemma conv_ren t u : t == u -> forall r, ren r t == ren r u.
Proof.
  induction 1; intros r; simpl; eauto.
  - rewrite beta_ren. auto.
  - replace (ren (up r) (ren S t)) with (ren S (ren r t)); auto. rewrite !ren_ren. now apply ren_ext.
Qed.
Lemma conv_swap t u : t == u -> forall h, h #zero = Z -> h #succ = cst #succ -> swap h t == swap h u.
Proof.
  induction 1; intros h h0 h1; simpl; eauto.
  - apply c_lam. apply IHconv; simpl; now rewrite ?h0, ?h1.
  - rewrite (swap_sub b h (fun c => ren S (h c))).
    + rewrite (sub_ext _ _ (scons (swap h a) var)) by now intros [|n]. auto.
    + intros c. rewrite sub_ren. apply sub_id. reflexivity.
  - rewrite h0. auto.
  - rewrite h1. auto.
  - rewrite swap_ren. auto.
Qed.

(* If t and u agree on something neither has ever seen, they agree. *)
Lemma unseen g t u : g <> #zero -> g <> #succ -> free g t -> free g u ->
  app t (cst g) == app u (cst g) -> t == u.
Proof.
  intros A B T U H.
  set (h := fun c => if tree_dec c g then var 0 else cst c).
  assert (K : forall c, c <> g -> h c = cst c) by (intros; unfold h; destruct (tree_dec c g); congruence).
  apply (conv_ren _ _) with (r := S) in H. apply conv_swap with (h := h) in H; auto.
  simpl in H. rewrite !(swap_id _ g h) in H by (auto using free_ren).
  replace (h g) with (var 0) in H by (unfold h; destruct (tree_dec g g); congruence).
  eapply c_trans; [apply c_sym, c_eta|]. eapply c_trans; [apply c_lam, H|apply c_eta].
Qed.

(* ---- What the trees of rules.txt mean ---- *)
Definition junk := cst #nil.
Definition nobody (n : nat) := junk.
Fixpoint num t := match t with pair (leaf 1) d => S (num d) | _ => 0 end.
Definition recursor := lam (lam (lam (lam (rc (var 2) (var 1) (var 0))))).

Fixpoint term t : tm := match t with
  | leaf _ => cst t
  | pair (leaf c) r => match c with
      | 5 | 15 => cst t                                       (* sort, thm *)
      | 9 => recursor                                         (* rec *)
      | 11 => lam (term r)                                    (* lam *)
      | 13 => var (num r)                                     (* var *)
      | _ => match r with
          | pair a b => match c with
              | 10 => app (app (cst #pi) (term a)) (lam (term b))
              | 12 => app (term a) (term b)
              | 14 => sub nobody (term b)                     (* def: closed *)
              | _ => junk end
          | _ => junk end end
  | _ => junk end.

Fixpoint value t : tm := match t with
  | leaf _ => cst t
  | pair (leaf c) r => match c with
      | 5 | 15 | 19 => cst t                                  (* sort, thm, gen *)
      | 9 => recursor
      | _ => match r with
          | pair a b => match c with
              | 16 => sub (env a) (lam (term b))              (* vlam *)
              | 17 => match b with                            (* vpi *)
                  | pair e B => app (app (cst #pi) (value a)) (sub (env e) (lam (term B)))
                  | _ => junk end
              | 18 => app (value a) (value b)                 (* sp *)
              | _ => junk end
          | _ => junk end end
  | _ => junk end
with env t : nat -> tm := match t with
  | pair (leaf 3) (pair v e) => scons (value v) (env e)       (* cons *)
  | _ => nobody end.

Notation G d := (#gen & d).
Fixpoint later k d := match k with 0 => d | S j => later j (#s & d) end.
(* d is an unused depth for t: neither it nor anything later occurs. *)
Definition unused d t := forall k, free (G (later k d)) (value t).

Definition Good (j : tree) : Prop := match j with
  | pair (leaf 20) (pair e (pair t v)) =>
      sub (env e) (term t) == value v /\
      forall d, free (G d) (sub (env e) (term t)) -> free (G d) (value v)
  | pair (leaf 21) (pair f (pair x v)) =>
      app (value f) (value x) == value v /\
      forall d, free (G d) (value f) -> free (G d) (value x) -> free (G d) (value v)
  | pair (leaf 22) (pair d (pair x y)) => unused d x -> unused d y -> value x == value y
  | _ => True end.

Lemma free_nobody d n : free (G d) (nobody n).
Proof. simpl. discriminate. Qed.
#[local] Hint Resolve free_nobody : core.
Fixpoint size t := match t with leaf _ => 0 | pair a b => S (size a + size b) end.
Lemma free_term d t : free (G d) (term t).
Proof.
  assert (A : forall n t, size t < n -> free (G d) (term t)); [|eauto].
  clear t. induction n; intros [c|[c|x y] r] L; simpl in L; try lia; try (simpl; discriminate).
  assert (R : free (G d) (term r)) by (apply IHn; lia).
  do 16 (destruct c as [|c]; [try exact R; destruct r as [?|a b]; simpl in L |- *; repeat split; try discriminate;
    try apply free_sub; auto; apply IHn; lia|]).
  destruct r; simpl; discriminate.
Qed.
#[local] Hint Resolve free_term : core.
Lemma free_closed d t : free (G d) (sub nobody (term t)).
Proof. apply free_sub; auto. Qed.
#[local] Hint Resolve free_closed : core.
Lemma free_open d b e x : free (G d) (sub (env e) (lam (term b))) -> free (G d) (value x) ->
  free (G d) (sub (env (#cons & (x & e))) (term b)).
Proof. intros A B. simpl. rewrite <- beta_env. apply free_sub; auto. intros [|n]; simpl; auto. Qed.

Lemma later_s k : forall d, later k (#s & d) = #s & later k d.
Proof. induction k; simpl; auto. Qed.
Lemma later_size k d : size d <= size (later k d).
Proof. induction k; simpl; auto. rewrite later_s. simpl. lia. Qed.
Lemma later_new k d : d <> later (S k) d.
Proof. simpl. rewrite later_s. intros E. apply (f_equal size) in E. simpl in E. pose proof (later_size k d). lia. Qed.
Lemma unused_gen d : unused (#s & d) (G d).
Proof. intros k. simpl. intros E. injection E. apply (later_new k d). Qed.
Lemma unused_next d t : unused d t -> unused (#s & d) t.
Proof. intros H k. apply (H (S k)). Qed.
#[local] Hint Resolve unused_next : core.

(* Two functions that agree on the unknown introduced at depth d agree. *)
Lemma agree d f g : free (G d) f -> free (G d) g -> app f (cst (G d)) == app g (cst (G d)) -> f == g.
Proof. intros. apply (unseen (G d)); auto; discriminate. Qed.

Lemma env_step b x e : app (sub (env e) (lam (term b))) (value x) == sub (env (#cons & (x & e))) (term b).
Proof. simpl. rewrite <- beta_env. auto. Qed.
Lemma recursor_step P p q n : app (app (app (app recursor P) p) q) n == rc p q n.
Proof.
  eapply c_trans. { do 3 (apply c_app; [|apply c_refl]). apply c_beta. } simpl.
  eapply c_trans. { do 2 (apply c_app; [|apply c_refl]). apply c_beta. } simpl.
  eapply c_trans. { apply c_app; [|apply c_refl]. apply c_beta. } simpl.
  eapply c_trans; [apply c_beta|]. simpl. rewrite ups_ren, !shift_sub. auto.
Qed.
#[local] Hint Resolve env_step recursor_step : core.
#[local] Hint Extern 1 (_ <> _) => discriminate : core.

Theorem rules_are_good t : Derivable t -> Good t.
Proof.
  assert (R : forall d, free (G d) recursor) by (simpl; tauto).
  induction 1; try exact I;
    repeat match goal with H : Good _ |- _ => simpl in H; destruct H as [? ?] || idtac end;
    unfold Good.
  all: try (split; [simpl; auto; fail|intros d F; first [exact F|apply R|simpl; discriminate]]).
  - (* a definition is closed: the names in scope do not touch it *)
    split; [|auto]. simpl. rewrite sub_sub. rewrite (sub_ext _ _ nobody) by reflexivity. auto.
  - split; auto.
  - split; [simpl; auto 6|]. intros d F. simpl in *. intuition.
  - split; [|intros d F; simpl in *; intuition]. simpl. eapply c_trans; [apply c_app; eauto|]; auto.
  - split; [eapply c_trans; [apply env_step|auto]|]. intros d F X. apply H1. now apply free_open.
  - split; [|simpl; tauto]. eapply c_trans; [apply recursor_step|]. simpl. auto.
  - split.
    + eapply c_trans; [apply recursor_step|]. simpl. eapply c_trans; [apply c_succ|].
      eapply c_trans; [|eassumption]. apply c_app; [auto|].
      eapply c_trans; [apply c_sym, recursor_step|]; eauto.
    + intros d F X. simpl in *. destruct F as [[[F1 F2] F3] F4], X as [X1 X2]. auto 8.
  - split; [simpl; auto|]. intros d F X. simpl. auto.
  - auto.
  - simpl. intros A B. apply c_app; [apply IHDerivable1|apply IHDerivable2]; intros k; [apply (A k)|apply (B k)|apply (A k)|apply (B k)].
  - (* two function types: compare them on the unknown introduced at depth d *)
    intros A B. simpl in *.
    assert (Eb : sub (env e_) (lam (term B_)) == sub (env f_) (lam (term C_))).
    { apply (agree d_); [apply (A 0)|apply (B 0)|].
      eapply c_trans; [apply (env_step B_ (G d_) e_)|]. eapply c_trans; [eassumption|].
      eapply c_trans; [|eapply c_trans; [apply c_sym; eassumption|apply c_sym, (env_step C_ (G d_) f_)]].
      apply IHDerivable4; intros k;
        [apply H6, (free_open (later k (#s & d_)) B_ e_ (G d_)); [exact (proj2 (A (S k)))|exact (unused_gen d_ k)]
        |apply H4, (free_open (later k (#s & d_)) C_ f_ (G d_)); [exact (proj2 (B (S k)))|exact (unused_gen d_ k)]]. }
    apply c_app; [apply c_app; [auto|]|exact Eb].
    apply IHDerivable1; intros k; [apply (A k)|apply (B k)].
  - (* two functions: the same, whatever they are *)
    intros A B. apply (agree d_); [apply (A 0)|apply (B 0)|].
    eapply c_trans; [eassumption|]. eapply c_trans; [|apply c_sym; eassumption].
    apply IHDerivable3; intros k;
      match goal with F : forall d, _ -> _ -> free _ (value ?x) |- free _ (value ?x) => apply F end;
      try apply (A (S k)); try apply (B (S k)); apply (unused_gen d_ k).
Qed.

(* ---- What follows ---- *)
Fixpoint number n := match n with 0 => #zero | S m => #sp & (#succ & number m) end.
Lemma number_unused n d : unused d (number n).
Proof. intros k. induction n; simpl; auto. Qed.
Lemma number_done n u : star (both #zero #succ) (value (number n)) u -> u = value (number n).
Proof.
  intros H. apply (stay _ _ (fun t => t = value (number n))) in H; auto; clear.
  - induction n; intros t u -> P; inversion P; subst; auto. simpl. f_equal; [|eapply IHn; eauto].
    match goal with H : par _ _ (cst _) _ |- _ => now inversion H end.
  - assert (N : forall n u, ~ eta (value (number n)) u).
    { clear. induction n; intros u E; inversion E; subst; [|eapply IHn; eauto].
      match goal with H : eta (cst _) _ |- _ => inversion H end. }
    intros t u -> E. now apply N in E.
Qed.

Lemma apart : #zero <> #succ. Proof. discriminate. Qed.

(* Hesper's rules never make two different numbers the same. *)
Theorem numbers_apart d m n : Derivable (#Same & (d & (number m & number n))) -> m = n.
Proof.
  intros H. apply rules_are_good in H. simpl in H.
  specialize (H (number_unused m d) (number_unused n d)).
  destruct (church_rosser #zero #succ _ _ H) as (w & A & B).
  apply number_done in A, B. subst w. clear H. revert n B.
  induction m; intros [|n] E; [reflexivity|discriminate E|discriminate E|].
  f_equal. apply IHm. simpl in E. now injection E.
Qed.
Corollary zero_is_not_one d : ~ Derivable (#Same & (d & (#zero & (#sp & (#succ & #zero))))).
Proof. intros H. now apply (numbers_apart d 0 1) in H. Qed.

(* Nor two different levels: Prop is never the same as Type. *)
Theorem levels_apart d i j : Derivable (#Same & (d & ((#sort & i) & (#sort & j)))) -> i = j.
Proof.
  intros H. apply rules_are_good in H. simpl in H.
  assert (E : #sort & i = #sort & j).
  { apply (constants_apart #zero #succ), H; intros k; simpl; discriminate. }
  now injection E.
Qed.

Print Assumptions numbers_apart.
Print Assumptions levels_apart.
