(* Untyped terms with one binder, their computation, and Church-Rosser.

   Everything Hesper calls "the same by computation" will be read as conversion
   here. The point of this file is that conversion never goes too far: two terms
   that are converted have a common reduct. *)

From Coq Require Import Arith Lia List.

Inductive tree := leaf (n : nat) | pair (a b : tree).
Definition tree_dec : forall a b : tree, {a = b} + {a <> b}.
Proof. decide equality. apply Nat.eq_dec. Defined.

(* Constants are named by trees. rc is recursion on numbers, given all it needs. *)
Inductive tm := var (n : nat) | cst (c : tree) | app (f a : tm) | lam (b : tm) | rc (p q n : tm).

Definition up (r : nat -> nat) n := match n with 0 => 0 | S m => S (r m) end.
Fixpoint ren r t := match t with
  | var n => var (r n) | cst c => cst c | app f a => app (ren r f) (ren r a)
  | lam b => lam (ren (up r) b) | rc p q n => rc (ren r p) (ren r q) (ren r n) end.
Definition ups (s : nat -> tm) n := match n with 0 => var 0 | S m => ren S (s m) end.
Fixpoint sub s t := match t with
  | var n => s n | cst c => cst c | app f a => app (sub s f) (sub s a)
  | lam b => lam (sub (ups s) b) | rc p q n => rc (sub s p) (sub s q) (sub s n) end.
Definition scons (a : tm) (s : nat -> tm) n := match n with 0 => a | S m => s m end.
Notation "b '.[' a ']'" := (sub (scons a var) b) (at level 2, left associativity).

Lemma ren_ext t : forall r s, (forall n, r n = s n) -> ren r t = ren s t.
Proof. induction t; intros r s H; simpl; f_equal; auto. apply IHt. intros [|n]; simpl; auto. Qed.
Lemma sub_ext t : forall r s, (forall n, r n = s n) -> sub r t = sub s t.
Proof. induction t; intros r s H; simpl; f_equal; auto. apply IHt. intros [|n]; simpl; auto. now rewrite H. Qed.
Lemma ren_ren t : forall r s, ren r (ren s t) = ren (fun n => r (s n)) t.
Proof. induction t; intros; simpl; f_equal; auto. rewrite IHt. apply ren_ext. now intros [|n]. Qed.
Lemma sub_ren t : forall s r, sub s (ren r t) = sub (fun n => s (r n)) t.
Proof. induction t; intros; simpl; f_equal; auto. rewrite IHt. apply sub_ext. now intros [|n]. Qed.
Lemma ren_sub t : forall r s, ren r (sub s t) = sub (fun n => ren r (s n)) t.
Proof. induction t; intros; simpl; f_equal; auto. rewrite IHt. apply sub_ext. intros [|n]; simpl; auto.
  rewrite !ren_ren. now apply ren_ext. Qed.
Lemma sub_sub t : forall r s, sub r (sub s t) = sub (fun n => sub r (s n)) t.
Proof. induction t; intros; simpl; f_equal; auto. rewrite IHt. apply sub_ext. intros [|n]; simpl; auto.
  rewrite sub_ren, ren_sub. now apply sub_ext. Qed.
Lemma sub_id t : forall s, (forall n, s n = var n) -> sub s t = t.
Proof. induction t; intros; simpl; f_equal; auto. apply IHt. intros [|n]; simpl; auto. now rewrite H. Qed.
Lemma ren_is_sub t : forall r, ren r t = sub (fun n => var (r n)) t.
Proof. induction t; intros; simpl; f_equal; auto. rewrite IHt. apply sub_ext. now intros [|n]. Qed.
Lemma shift_sub t a : (ren S t).[a] = t.
Proof. rewrite sub_ren. now apply sub_id. Qed.
Lemma beta_ren r b a : ren r b.[a] = (ren (up r) b).[ren r a].
Proof. rewrite ren_sub, sub_ren. apply sub_ext. now intros [|n]. Qed.
Lemma beta_sub s b a : sub s b.[a] = (sub (ups s) b).[sub s a].
Proof. rewrite !sub_sub. apply sub_ext. intros [|n]; simpl; auto. now rewrite shift_sub. Qed.
Lemma beta_env s b a : (sub (ups s) b).[a] = sub (scons a s) b.
Proof. rewrite sub_sub. apply sub_ext. intros [|n]; simpl; auto. apply shift_sub. Qed.
Lemma ups_ren s t : sub (ups s) (ren S t) = ren S (sub s t).
Proof. rewrite sub_ren, ren_sub. now apply sub_ext. Qed.

(* A shifted term does not mention variable 0, and only shifted terms do not. *)
Fixpoint upn k r := match k with 0 => r | S j => up (upn j r) end.
Lemma upn_var k : forall r n m, upn k (up r) n = upn k S m -> exists v, n = upn k S v /\ m = upn k r v.
Proof.
  induction k; simpl; intros r n m H.
  - destruct n; simpl in H; [discriminate|]. injection H as <-. now exists n.
  - destruct n, m; simpl in *; try discriminate; [now exists 0|].
    injection H as H. destruct (IHk _ _ _ H) as (v & -> & ->). now exists (S v).
Qed.
Lemma unshift_gen t : forall k r u, ren (upn k (up r)) t = ren (upn k S) u ->
  exists v, t = ren (upn k S) v /\ u = ren (upn k r) v.
Proof.
  induction t; intros k r u H; destruct u; simpl in H; try discriminate; injection H; intros.
  - destruct (upn_var _ _ _ _ H0) as (v & -> & ->). now exists (var v).
  - exists (cst c). simpl. split; congruence.
  - destruct (IHt1 _ _ _ H1) as (a & -> & ->), (IHt2 _ _ _ H0) as (b & -> & ->). now exists (app a b).
  - destruct (IHt (S k) r u H0) as (a & -> & ->). now exists (lam a).
  - destruct (IHt1 _ _ _ H2) as (a & -> & ->), (IHt2 _ _ _ H1) as (b & -> & ->), (IHt3 _ _ _ H0) as (c & -> & ->).
    now exists (rc a b c).
Qed.
Lemma unshift t r u : ren (up r) t = ren S u -> exists v, t = ren S v /\ u = ren r v.
Proof. exact (unshift_gen t 0 r u). Qed.
Lemma shift_inj t u : ren S t = ren S u -> t = u.
Proof. intros H. rewrite <- (shift_sub t (var 0)), <- (shift_sub u (var 0)). now rewrite H. Qed.

Section Computation.
Variables zero succ : tree.
Hypothesis apart : zero <> succ.
Notation Z := (cst zero).
Notation Su n := (app (cst succ) n).

(* ---- Several computing steps at once ---- *)
Inductive par : tm -> tm -> Prop :=
| p_var n : par (var n) (var n)
| p_cst c : par (cst c) (cst c)
| p_app f f' a a' : par f f' -> par a a' -> par (app f a) (app f' a')
| p_lam b b' : par b b' -> par (lam b) (lam b')
| p_rc p p' q q' n n' : par p p' -> par q q' -> par n n' -> par (rc p q n) (rc p' q' n')
| p_beta b b' a a' : par b b' -> par a a' -> par (app (lam b) a) b'.[a']
| p_zero p p' q : par p p' -> par (rc p q Z) p'
| p_succ p p' q q' n n' : par p p' -> par q q' -> par n n' ->
    par (rc p q (Su n)) (app (app q' n') (rc p' q' n')).
Hint Constructors par : core.

Lemma par_refl t : par t t. Proof. induction t; auto. Qed.
Hint Resolve par_refl : core.
Lemma par_ren t u : par t u -> forall r, par (ren r t) (ren r u).
Proof. induction 1; intros; simpl; auto. rewrite beta_ren. auto. Qed.
Lemma par_sub t u : par t u -> forall r s, (forall n, par (r n) (s n)) -> par (sub r t) (sub s u).
Proof.
  assert (L : forall r s, (forall n, par (r n) (s n)) -> forall n, par (ups r n) (ups s n)).
  { intros r s H [|n]; simpl; auto. now apply par_ren. }
  induction 1; intros r s Hs; simpl; auto. rewrite beta_sub. auto.
Qed.
Lemma par_beta b b' a a' : par b b' -> par a a' -> par b.[a] b'.[a'].
Proof. intros. apply par_sub; auto. intros [|n]; simpl; auto. Qed.
(* Use an induction hypothesis on whatever it fits, and forget what was used. *)
Ltac unren := repeat match goal with
  | IH : forall r u, _ (ren r ?t) u -> _, H : _ (ren _ ?t) ?u |- _ =>
      destruct (IH _ _ H) as (? & ? & ?); clear H; subst end.
Ltac shape := repeat match goal with
  | H : _ = ren _ ?t |- _ => is_var t; destruct t; simpl in H; try discriminate H
  | H : ren _ ?t = _ |- _ => is_var t; destruct t; simpl in H; try discriminate H
  | H : lam _ = lam _ |- _ => injection H; clear H; intros; subst
  | H : app _ _ = app _ _ |- _ => injection H; clear H; intros; subst
  | H : cst _ = cst _ |- _ => injection H; clear H; intros; subst end.

Lemma par_unren t : forall r u, par (ren r t) u -> exists v, u = ren r v /\ par t v.
Proof.
  induction t; intros r u H; simpl in H.
  - inversion H; subst. exists (var n); auto.
  - inversion H; subst. exists (cst c); auto.
  - inversion H; subst.
    + unren. eexists (app _ _); simpl; eauto.
    + destruct t1; simpl in *; try discriminate. shape.
      match goal with B : par (ren (up r) t1) ?b |- _ =>
        destruct (IHt1 r (lam b)) as (v & E & P); [simpl; auto|] end.
      unren. destruct v; simpl in E; try discriminate. injection E; intros; subst.
      eexists. split; [symmetry; apply beta_ren|]. inversion P; subst; auto.
  - inversion H; subst. unren. eexists (lam _); simpl; eauto.
  - inversion H; subst.
    + unren. eexists (rc _ _ _); simpl; eauto.
    + destruct t3; simpl in *; try discriminate. shape. unren. eauto.
    + destruct t3; simpl in *; try discriminate. shape.
      match goal with B : par (ren r t3_2) ?b |- _ =>
        destruct (IHt3 r (Su b)) as (v & E & P); [simpl; auto|] end.
      unren. destruct v; simpl in E; try discriminate. destruct v1; simpl in E; try discriminate.
      injection E; intros; subst. inversion P; subst.
      eexists (app (app _ _) (rc _ _ _)); simpl; eauto 8.
Qed.

(* Do everything that can be done now. Every other choice can still catch up. *)
Fixpoint dev t := match t with
  | var n => var n | cst c => cst c | lam b => lam (dev b)
  | app f a => match f with lam b => (dev b).[dev a] | _ => app (dev f) (dev a) end
  | rc p q n => match n with
      | cst c => if tree_dec c zero then dev p else rc (dev p) (dev q) (dev n)
      | app (cst c) m => if tree_dec c succ then app (app (dev q) (dev m)) (rc (dev p) (dev q) (dev m))
                         else rc (dev p) (dev q) (dev n)
      | _ => rc (dev p) (dev q) (dev n) end end.
Lemma par_dev t u : par t u -> par u (dev t).
Proof.
  induction 1.
  - simpl; auto.
  - simpl; auto.
  - destruct f; simpl in *; auto. inversion H; subst. inversion IHpar1; subst. auto.
  - simpl; auto.
  - destruct n; simpl in *; auto.
    + destruct (tree_dec c zero); subst; auto. inversion H1; subst. auto.
    + destruct n1; simpl in *; auto. destruct (tree_dec c succ); subst; auto.
      inversion H1; subst. inversion H4; subst. inversion IHpar3; subst. auto.
  - simpl. now apply par_beta.
  - simpl. destruct (tree_dec zero zero); [auto|congruence].
  - simpl. destruct (tree_dec succ succ); [auto|congruence].
Qed.

(* ---- One step of forgetting a pointless wrapper: lam x. f x  is  f ---- *)
Inductive eta : tm -> tm -> Prop :=
| e_eta t : eta (lam (app (ren S t) (var 0))) t
| e_app1 f f' a : eta f f' -> eta (app f a) (app f' a)
| e_app2 f a a' : eta a a' -> eta (app f a) (app f a')
| e_lam b b' : eta b b' -> eta (lam b) (lam b')
| e_rc1 p p' q n : eta p p' -> eta (rc p q n) (rc p' q n)
| e_rc2 p q q' n : eta q q' -> eta (rc p q n) (rc p q' n)
| e_rc3 p q n n' : eta n n' -> eta (rc p q n) (rc p q n').
Hint Constructors eta : core.

Inductive star (R : tm -> tm -> Prop) : tm -> tm -> Prop :=
| s_refl t : star R t t
| s_step t u v : R t u -> star R u v -> star R t v.
Hint Constructors star : core.
Lemma star_trans R t u v : star R t u -> star R u v -> star R t v.
Proof. induction 1; eauto. Qed.
Lemma star_one (R : tm -> tm -> Prop) t u : R t u -> star R t u. Proof. eauto. Qed.
Hint Resolve star_one : core.
Lemma star_map R (f : tm -> tm) : (forall t u, R t u -> R (f t) (f u)) ->
  forall t u, star R t u -> star R (f t) (f u).
Proof. induction 2; eauto. Qed.

Lemma etas_app f f' a a' : star eta f f' -> star eta a a' -> star eta (app f a) (app f' a').
Proof. intros. eapply star_trans; [apply (star_map eta (fun x => app x a)) | apply (star_map eta (app f'))]; auto. Qed.
Lemma etas_lam b b' : star eta b b' -> star eta (lam b) (lam b').
Proof. apply star_map; auto. Qed.
Lemma etas_rc p p' q q' n n' : star eta p p' -> star eta q q' -> star eta n n' -> star eta (rc p q n) (rc p' q' n').
Proof. intros. eapply star_trans; [apply (star_map eta (fun x => rc x q n))|eapply star_trans;
  [apply (star_map eta (fun x => rc p' x n)) | apply (star_map eta (rc p' q'))]]; eauto. Qed.
Hint Resolve etas_app etas_lam etas_rc : core.

Lemma eta_ren t u : eta t u -> forall r, eta (ren r t) (ren r u).
Proof. induction 1; intros; simpl; auto.
  replace (ren (up r) (ren S t)) with (ren S (ren r t)); auto. rewrite !ren_ren. now apply ren_ext. Qed.
Lemma eta_sub t u : eta t u -> forall s, eta (sub s t) (sub s u).
Proof. induction 1; intros; simpl; auto. rewrite ups_ren. auto. Qed.
Lemma eta_sub_arg t : forall r s, (forall n, star eta (r n) (s n)) -> star eta (sub r t) (sub s t).
Proof. induction t; intros; simpl; auto. apply etas_lam, IHt. intros [|n]; simpl; auto.
  apply star_map; auto. intros. now apply eta_ren. Qed.
Lemma etas_beta b b' a a' : star eta b b' -> star eta a a' -> star eta b.[a] b'.[a'].
Proof. intros. eapply star_trans; [apply (star_map eta (fun x => x.[a])); [intros; now apply eta_sub|eauto]|].
  apply eta_sub_arg. intros [|n]; simpl; auto. Qed.
Lemma eta_unren t : forall r u, eta (ren r t) u -> exists v, u = ren r v /\ eta t v.
Proof.
  induction t; intros r u H; simpl in H; inversion H; subst; unren;
    try (eexists (app _ _); simpl; eauto; fail); try (eexists (lam _); simpl; eauto; fail);
    try (eexists (rc _ _ _); simpl; eauto; fail).
  destruct t; simpl in *; try discriminate.
  match goal with E : app _ _ = app _ _ |- _ => injection E; intros V U end.
  destruct t2; simpl in V; try discriminate. destruct n; simpl in V; try discriminate.
  destruct (unshift _ _ _ (eq_sym U)) as (v & -> & ->). exists v; auto.
Qed.

(* Two unwrappings always meet again in at most one step each. *)
Definition eta01 t u := t = u \/ eta t u.
Lemma e01_same t : eta01 t t. Proof. now left. Qed.
Lemma e01_step t u : eta t u -> eta01 t u. Proof. now right. Qed.
Lemma e01_map (f : tm -> tm) : (forall t u, eta t u -> eta (f t) (f u)) -> forall t u, eta01 t u -> eta01 (f t) (f u).
Proof. intros H t u [->|E]; [now left|right; auto]. Qed.
Hint Resolve e01_same e01_step : core.
Lemma eta_diamond t u : eta t u -> forall v, eta t v -> exists w, eta01 u w /\ eta01 v w.
Proof.
  assert (W : forall t v, eta (app (ren S t) (var 0)) v -> exists w, v = app (ren S w) (var 0) /\ eta t w).
  { intros t0 v0 H. inversion H; subst.
    - match goal with E : eta (ren S _) _ |- _ => destruct (eta_unren _ _ _ E) as (w & -> & ?) end. eauto.
    - match goal with E : eta (var _) _ |- _ => inversion E end. }
  induction 1; intros v H1; inversion H1; subst;
    try (match goal with E : ren S _ = ren S _ |- _ => apply shift_inj in E; subst end);
    try (match goal with E : eta (app (ren S _) (var 0)) _ |- _ => destruct (W _ _ E) as (w & -> & ?) end);
    try (exists w; split; auto; fail); try (eexists; split; apply e01_same);
    try (match goal with IH : forall v, eta ?t v -> _, E : eta ?t _ |- _ => destruct (IH _ E) as (w & A & B) end);
    try (eexists; split; right; eauto; fail).
  - exists (app w a). split; apply (e01_map (fun x => app x a)); auto.
  - exists (app f w). split; apply (e01_map (app f)); auto.
  - exists (lam w). split; apply (e01_map lam); auto.
  - exists (rc w q n). split; apply (e01_map (fun x => rc x q n)); auto.
  - exists (rc p w n). split; apply (e01_map (fun x => rc p x n)); auto.
  - exists (rc p q w). split; apply (e01_map (rc p q)); auto.
Qed.

(* Computing and unwrapping do not get in each other's way. *)
Lemma par_eta t u : par t u -> forall v, eta t v -> exists w, star eta u w /\ par v w.
Proof.
  induction 1; intros v E.
  - inversion E.
  - inversion E.
  - inversion E; subst.
    + destruct (IHpar1 _ H4) as (w & ? & ?). eauto.
    + destruct (IHpar2 _ H4) as (w & ? & ?). eauto.
  - inversion E; subst.
    + inversion H; subst.
      * destruct (par_unren _ _ _ H2) as (w & -> & ?). inversion H4; subst. exists w. auto.
      * destruct v; simpl in *; try discriminate. injection H0; intros; subst.
        destruct (par_unren (lam v) S (lam b'0)) as (w & W & P); [simpl; auto|].
        destruct w; simpl in W; try discriminate. injection W; intros; subst.
        match goal with V : par (var 0) _ |- _ => inversion V; subst end. inversion P; subst.
        exists (lam w). split; auto.
        replace ((ren (up S) w).[var 0]) with w; auto.
        rewrite sub_ren. symmetry. apply sub_id. now intros [|n].
    + destruct (IHpar _ H1) as (w & ? & ?). eauto.
  - inversion E; subst.
    + destruct (IHpar1 _ H6) as (w & ? & ?). eauto 6.
    + destruct (IHpar2 _ H6) as (w & ? & ?). eauto 6.
    + destruct (IHpar3 _ H6) as (w & ? & ?). eauto 6.
  - inversion E; subst.
    + inversion H4; subst.
      * inversion H; subst.
        -- destruct (par_unren _ _ _ H3) as (w & -> & ?). inversion H6; subst.
           exists (app w a'). split; auto. simpl. rewrite shift_sub. auto.
        -- destruct f'; simpl in *; try discriminate. injection H1; intros; subst.
           destruct (par_unren (lam f') S (lam b'0)) as (w & W & P); [simpl; auto|].
           destruct w; simpl in W; try discriminate. injection W; intros; subst.
           match goal with V : par (var 0) _ |- _ => inversion V; subst end.
           inversion P; subst. exists (w.[a']). split; auto.
           replace ((ren (up S) w).[var 0]) with w; auto.
           rewrite sub_ren. symmetry. apply sub_id. now intros [|n].
      * destruct (IHpar1 _ H2) as (w & ? & ?). exists (w.[a']). split; auto. now apply etas_beta.
    + destruct (IHpar2 _ H4) as (w & ? & ?). exists (b'.[w]). split; auto. now apply etas_beta.
  - inversion E; subst.
    + destruct (IHpar _ H4) as (w & ? & ?). eauto.
    + eauto.
    + inversion H4.
  - inversion E; subst.
    + destruct (IHpar1 _ H6) as (w & ? & ?). eauto 8.
    + destruct (IHpar2 _ H6) as (w & ? & ?). eauto 8.
    + inversion H6; subst.
      * match goal with V : eta (cst _) _ |- _ => inversion V end.
      * match goal with V : eta n _ |- _ => destruct (IHpar3 _ V) as (w & ? & ?) end.
        exists (app (app q' w) (rc p' q' w)). split; auto 8.
Qed.

(* ---- Putting squares together ---- *)
Lemma eta_strip t u v : eta01 t u -> star eta t v -> exists w, star eta u w /\ eta01 v w.
Proof.
  intros H S. revert u H. induction S; intros u' H'; eauto.
  destruct H' as [<-|H']. { exists v. eauto. }
  destruct (eta_diamond _ _ H' _ H) as (w & A & B).
  destruct (IHS _ B) as (z & C & D). exists z. split; auto. destruct A as [<-|A]; eauto.
Qed.
Lemma eta_confluent t u : star eta t u -> forall v, star eta t v -> exists w, star eta u w /\ star eta v w.
Proof.
  induction 1; intros v' H'; eauto.
  destruct (eta_strip _ _ _ (or_intror H) H') as (w & A & B).
  destruct (IHstar _ A) as (z & C & D). exists z. split; auto. destruct B as [->|B]; eauto.
Qed.
Lemma par_strip t u v : par t u -> star par t v -> exists w, star par u w /\ par v w.
Proof. intros H S. revert u H. induction S; intros u' H'; eauto.
  destruct (IHS (dev t)) as (w & A & B); [now apply par_dev|].
  exists w. split; auto. econstructor; [|exact A]. now apply par_dev. Qed.
Lemma par_confluent t u : star par t u -> forall v, star par t v -> exists w, star par u w /\ star par v w.
Proof. induction 1; intros v' H'; eauto. destruct (par_strip _ _ _ H H') as (w & A & B).
  destruct (IHstar _ A) as (z & C & D). exists z. eauto. Qed.
Lemma commute1 t v : star eta t v -> forall u, par t u -> exists w, star eta u w /\ par v w.
Proof. induction 1; intros u' H'; eauto. destruct (par_eta _ _ H' _ H) as (w & A & B).
  destruct (IHstar _ B) as (z & C & D). exists z. split; auto. eapply star_trans; eauto. Qed.
Lemma commute t u : star par t u -> forall v, star eta t v -> exists w, star eta u w /\ star par v w.
Proof. induction 1; intros v' H'; eauto. destruct (commute1 _ _ H' _ H) as (w & A & B).
  destruct (IHstar _ A) as (z & C & D). exists z. eauto. Qed.

Definition both t u := exists m, star par t m /\ star eta m u.
Lemma both_diamond t u v : both t u -> both t v -> exists w, both u w /\ both v w.
Proof.
  intros (a & A1 & A2) (b & B1 & B2).
  destruct (par_confluent _ _ A1 _ B1) as (c & C1 & C2).
  destruct (commute _ _ C1 _ A2) as (d & D1 & D2), (commute _ _ C2 _ B2) as (e & E1 & E2).
  destruct (eta_confluent _ _ D1 _ E1) as (w & W1 & W2).
  exists w. split; [exists d | exists e]; auto.
Qed.
Lemma both_strip t u v : both t u -> star both t v -> exists w, star both u w /\ both v w.
Proof. intros H S. revert u H. induction S; intros u' H'; eauto.
  destruct (both_diamond _ _ _ H' H) as (w & A & B). destruct (IHS _ B) as (z & C & D). eauto. Qed.
Lemma both_confluent t u : star both t u -> forall v, star both t v -> exists w, star both u w /\ star both v w.
Proof. induction 1; intros v' H'; eauto. destruct (both_strip _ _ _ H H') as (w & A & B).
  destruct (IHstar _ A) as (z & C & D). exists z. eauto. Qed.

(* ---- Conversion ---- *)
Inductive conv : tm -> tm -> Prop :=
| c_refl t : conv t t
| c_sym t u : conv t u -> conv u t
| c_trans t u v : conv t u -> conv u v -> conv t v
| c_app f f' a a' : conv f f' -> conv a a' -> conv (app f a) (app f' a')
| c_lam b b' : conv b b' -> conv (lam b) (lam b')
| c_rc p p' q q' n n' : conv p p' -> conv q q' -> conv n n' -> conv (rc p q n) (rc p' q' n')
| c_beta b a : conv (app (lam b) a) b.[a]
| c_zero p q : conv (rc p q Z) p
| c_succ p q n : conv (rc p q (Su n)) (app (app q n) (rc p q n))
| c_eta t : conv (lam (app (ren S t) (var 0))) t.

Lemma both_par t u : par t u -> both t u. Proof. exists u; auto. Qed.
Lemma both_eta t u : star eta t u -> both t u. Proof. exists t; auto. Qed.
Lemma star_cong (f : tm -> tm) : (forall t u, par t u -> par (f t) (f u)) -> (forall t u, eta t u -> eta (f t) (f u)) ->
  forall t u, star both t u -> star both (f t) (f u).
Proof. intros P E. apply star_map. intros t u (m & A & B). exists (f m). split; now apply star_map. Qed.

Theorem church_rosser t u : conv t u -> exists w, star both t w /\ star both u w.
Proof.
  induction 1.
  - eauto.
  - destruct IHconv as (w & ? & ?). eauto.
  - destruct IHconv1 as (a & A1 & A2), IHconv2 as (b & B1 & B2).
    destruct (both_confluent _ _ A2 _ B1) as (c & C1 & C2). exists c. split; eapply star_trans; eauto.
  - destruct IHconv1 as (w & A1 & A2), IHconv2 as (z & B1 & B2). exists (app w z).
    split; (eapply star_trans; [apply (star_cong (fun x => app x _))|apply (star_cong (app w))]); auto.
  - destruct IHconv as (w & ? & ?). exists (lam w). split; apply star_cong; auto.
  - destruct IHconv1 as (x & A1 & A2), IHconv2 as (y & B1 & B2), IHconv3 as (z & C1 & C2). exists (rc x y z).
    split; (eapply star_trans; [apply (star_cong (fun a => rc a _ _)); eauto|
      eapply star_trans; [apply (star_cong (fun a => rc x a _)); eauto|apply (star_cong (rc x y)); auto]]).
  - exists (b.[a]). split; [apply star_one, both_par|]; auto.
  - exists p. split; [apply star_one, both_par|]; auto.
  - exists (app (app q n) (rc p q n)). split; [apply star_one, both_par|]; auto.
  - exists t. split; [apply star_one, both_eta|]; auto.
Qed.

(* Things that are finished stay as they are. *)
Lemma stay (P : tm -> Prop) : (forall t u, P t -> par t u -> P u) -> (forall t u, P t -> eta t u -> P u) ->
  forall t u, star both t u -> P t -> P u.
Proof.
  intros A B t u H. induction H; auto. intros p. apply IHstar. destruct H as (m & M & N).
  assert (Q : P m). { clear - A p M. induction M; eauto. } clear - B Q N. induction N; eauto.
Qed.
Lemma cst_stays c u : star both (cst c) u -> u = cst c.
Proof. intros H. apply (stay (fun t => t = cst c)) in H; auto; intros t v -> S; inversion S; auto. Qed.

Theorem constants_apart c d : conv (cst c) (cst d) -> c = d.
Proof. intros H. destruct (church_rosser _ _ H) as (w & A & B). apply cst_stays in A, B. congruence. Qed.
(* A constant is never a constant applied to something. *)
Theorem constant_not_applied c d a : conv (cst c) (app (cst d) a) -> False.
Proof.
  intros H. destruct (church_rosser _ _ H) as (w & A & B). apply cst_stays in A. subst.
  apply (stay (fun t => exists x, t = app (cst d) x)) in B; [|..|eauto].
  - destruct B; discriminate.
  - intros t v (x & ->) S. inversion S; subst. inversion H2; subst. eauto.
  - intros t v (x & ->) S. inversion S; subst; [inversion H3|]. eauto.
Qed.
End Computation.
