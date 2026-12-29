(* Second formal proof of Theorems 1 and 2, independent of the Lean development.

   Here formulas have named variables, and the calculi are the textbook Hilbert systems
   with the usual side conditions on substitution. The Lean version uses de Bruijn indices
   instead. No axioms are used.

   Compile with: coqc qgrz_companion.v  (Coq 8.18, standard library only) *)
From Coq Require Import Arith List Bool Lia.
Import ListNotations.

Definition var := nat.

(* ------------------------------------------------------------------------------------ *)
(** * Formulas *)

(** Intuitionistic formulas. [IAt p xs] is the predicate letter [p], applied to [xs]. *)
Inductive ifml :=
| IAt (p : nat) (xs : list var)
| IBot
| IAnd (a b : ifml)
| IOr (a b : ifml)
| IImp (a b : ifml)
| IAll (x : var) (a : ifml)
| IEx (x : var) (a : ifml).

(** Modal formulas. *)
Inductive mfml :=
| MAt (p : nat) (xs : list var)
| MBot
| MAnd (a b : mfml)
| MOr (a b : mfml)
| MImp (a b : mfml)
| MAll (x : var) (a : mfml)
| MEx (x : var) (a : mfml)
| MBox (a : mfml).

Notation INeg a := (IImp a IBot).
Notation MNeg a := (MImp a MBot).

(** [ifree x a]: the variable [x] occurs free in [a]. *)
Fixpoint ifree (x : var) (a : ifml) : bool :=
  match a with
  | IAt _ xs => existsb (Nat.eqb x) xs
  | IBot => false
  | IAnd a b | IOr a b | IImp a b => ifree x a || ifree x b
  | IAll z a | IEx z a => negb (z =? x) && ifree x a
  end.

Fixpoint mfree (x : var) (a : mfml) : bool :=
  match a with
  | MAt _ xs => existsb (Nat.eqb x) xs
  | MBot => false
  | MAnd a b | MOr a b | MImp a b => mfree x a || mfree x b
  | MAll z a | MEx z a => negb (z =? x) && mfree x a
  | MBox a => mfree x a
  end.

(** [isub x y a]: replace every free occurrence of [x] in [a] by [y]. *)
Fixpoint isub (x y : var) (a : ifml) : ifml :=
  match a with
  | IAt p xs => IAt p (map (fun z => if z =? x then y else z) xs)
  | IBot => IBot
  | IAnd a b => IAnd (isub x y a) (isub x y b)
  | IOr a b => IOr (isub x y a) (isub x y b)
  | IImp a b => IImp (isub x y a) (isub x y b)
  | IAll z a => IAll z (if z =? x then a else isub x y a)
  | IEx z a => IEx z (if z =? x then a else isub x y a)
  end.

Fixpoint msub (x y : var) (a : mfml) : mfml :=
  match a with
  | MAt p xs => MAt p (map (fun z => if z =? x then y else z) xs)
  | MBot => MBot
  | MAnd a b => MAnd (msub x y a) (msub x y b)
  | MOr a b => MOr (msub x y a) (msub x y b)
  | MImp a b => MImp (msub x y a) (msub x y b)
  | MAll z a => MAll z (if z =? x then a else msub x y a)
  | MEx z a => MEx z (if z =? x then a else msub x y a)
  | MBox a => MBox (msub x y a)
  end.

(** [iok x y a]: the variable [y] is free for [x] in [a], that is, no free occurrence of [x]
    lies in the scope of a quantifier over [y]. *)
Fixpoint iok (x y : var) (a : ifml) : bool :=
  match a with
  | IAt _ _ | IBot => true
  | IAnd a b | IOr a b | IImp a b => iok x y a && iok x y b
  | IAll z a | IEx z a => (z =? x) || negb (ifree x a) || (negb (z =? y) && iok x y a)
  end.

Fixpoint mok (x y : var) (a : mfml) : bool :=
  match a with
  | MAt _ _ | MBot => true
  | MAnd a b | MOr a b | MImp a b => mok x y a && mok x y b
  | MAll z a | MEx z a => (z =? x) || negb (mfree x a) || (negb (z =? y) && mok x y a)
  | MBox a => mok x y a
  end.

(* ------------------------------------------------------------------------------------ *)
(** * Calculi and translation *)

(** Intuitionistic predicate logic. *)
Inductive QInt : ifml -> Prop :=
| i_k a b : QInt (IImp a (IImp b a))
| i_s a b c : QInt (IImp (IImp a (IImp b c)) (IImp (IImp a b) (IImp a c)))
| i_andI a b : QInt (IImp a (IImp b (IAnd a b)))
| i_andL a b : QInt (IImp (IAnd a b) a)
| i_andR a b : QInt (IImp (IAnd a b) b)
| i_orL a b : QInt (IImp a (IOr a b))
| i_orR a b : QInt (IImp b (IOr a b))
| i_orE a b c : QInt (IImp (IImp a c) (IImp (IImp b c) (IImp (IOr a b) c)))
| i_botE a : QInt (IImp IBot a)
| i_allE z t a : iok z t a = true -> QInt (IImp (IAll z a) (isub z t a))
| i_allD z a b : ifree z b = false -> QInt (IImp (IAll z (IImp b a)) (IImp b (IAll z a)))
| i_exI z t a : iok z t a = true -> QInt (IImp (isub z t a) (IEx z a))
| i_exD z a b : ifree z b = false -> QInt (IImp (IAll z (IImp a b)) (IImp (IEx z a) b))
| i_mp a b : QInt (IImp a b) -> QInt a -> QInt b
| i_gen z a : QInt a -> QInt (IAll z a).

(** The predicate Grzegorczyk logic: classical predicate logic, S4 and Grzegorczyk's axiom.
    The Barcan formula is not an axiom. *)
Inductive QGrz : mfml -> Prop :=
| m_k a b : QGrz (MImp a (MImp b a))
| m_s a b c : QGrz (MImp (MImp a (MImp b c)) (MImp (MImp a b) (MImp a c)))
| m_andI a b : QGrz (MImp a (MImp b (MAnd a b)))
| m_andL a b : QGrz (MImp (MAnd a b) a)
| m_andR a b : QGrz (MImp (MAnd a b) b)
| m_orL a b : QGrz (MImp a (MOr a b))
| m_orR a b : QGrz (MImp b (MOr a b))
| m_orE a b c : QGrz (MImp (MImp a c) (MImp (MImp b c) (MImp (MOr a b) c)))
| m_dne a : QGrz (MImp (MNeg (MNeg a)) a)
| m_allE z t a : mok z t a = true -> QGrz (MImp (MAll z a) (msub z t a))
| m_allD z a b : mfree z b = false -> QGrz (MImp (MAll z (MImp b a)) (MImp b (MAll z a)))
| m_exI z t a : mok z t a = true -> QGrz (MImp (msub z t a) (MEx z a))
| m_exD z a b : mfree z b = false -> QGrz (MImp (MAll z (MImp a b)) (MImp (MEx z a) b))
| m_boxK a b : QGrz (MImp (MBox (MImp a b)) (MImp (MBox a) (MBox b)))
| m_boxT a : QGrz (MImp (MBox a) a)
| m_box4 a : QGrz (MImp (MBox a) (MBox (MBox a)))
| m_grz a : QGrz (MImp (MBox (MImp (MBox (MImp a (MBox a))) a)) a)
| m_mp a b : QGrz (MImp a b) -> QGrz a -> QGrz b
| m_gen z a : QGrz a -> QGrz (MAll z a)
| m_nec a : QGrz a -> QGrz (MBox a).

(** The Gödel translation. *)
Fixpoint T (a : ifml) : mfml :=
  match a with
  | IAt p xs => MBox (MAt p xs)
  | IBot => MBot
  | IAnd a b => MAnd (T a) (T b)
  | IOr a b => MOr (T a) (T b)
  | IImp a b => MBox (MImp (T a) (T b))
  | IAll x a => MBox (MAll x (T a))
  | IEx x a => MEx x (T a)
  end.

(** The two formulas, with the variables [x = 0] and [y = 1]. *)
Definition x : var := 0.
Definition y : var := 1.
Notation P z := (IAt 0 [z]).
Notation Q z := (IAt 1 [z]).

(** ~(~∀x(Px → Qx) ∧ ~∀y(∀x(Px → Qx ∨ Py) → Py)) *)
Definition Theta : ifml :=
  INeg (IAnd (INeg (IAll x (IImp (P x) (Q x))))
             (INeg (IAll y (IImp (IAll x (IImp (P x) (IOr (Q x) (P y)))) (P y))))).

(** Γ = ∀x(~~Px → Px) *)
Definition Gamma : ifml := IAll x (IImp (INeg (INeg (P x))) (P x)).

(** (∀y(∀x(~~Px → Px ∨ ~~Py) → ~~Py ∨ Γ) → Γ) → Γ *)
Definition Theta1 : ifml :=
  IImp (IImp (IAll y (IImp (IAll x (IImp (INeg (INeg (P x))) (IOr (P x) (INeg (INeg (P y))))))
                           (IOr (INeg (INeg (P y))) Gamma)))
             Gamma) Gamma.

(* ------------------------------------------------------------------------------------ *)
(** * Kripke models with constant domain nat *)

Definition upd (e : var -> nat) (z : var) (d : nat) : var -> nat :=
  fun t => if t =? z then d else e t.

Section Semantics.

Variables (W : Type) (R : W -> W -> Prop) (V : W -> nat -> list nat -> Prop).
Hypothesis R_refl : forall w, R w w.
Hypothesis R_trans : forall u v w, R u v -> R v w -> R u w.
Hypothesis V_mono : forall w v p ds, R w v -> V w p ds -> V v p ds.

Fixpoint fo (w : W) (e : var -> nat) (a : ifml) : Prop :=
  match a with
  | IAt p xs => V w p (map e xs)
  | IBot => False
  | IAnd a b => fo w e a /\ fo w e b
  | IOr a b => fo w e a \/ fo w e b
  | IImp a b => forall v, R w v -> fo v e a -> fo v e b
  | IAll z a => forall v, R w v -> forall d, fo v (upd e z d) a
  | IEx z a => exists d, fo w (upd e z d) a
  end.

Lemma fo_mono a : forall w v e, R w v -> fo w e a -> fo v e a.
Proof.
  induction a as [p xs| |a IHa b IHb|a IHa b IHb|a IHa b IHb|z a IHa|z a IHa];
    simpl; intros w v e Hwv H; eauto.
  - destruct H; split; eauto.
  - destruct H; [left | right]; eauto.
  - destruct H as [d H]; exists d; eauto.
Qed.

(** Only the values of the free variables matter. *)
Lemma fo_ext a : forall w e e', (forall t, ifree t a = true -> e t = e' t) ->
  (fo w e a <-> fo w e' a).
Proof.
  induction a as [p xs| |a IHa b IHb|a IHa b IHb|a IHa b IHb|z a IHa|z a IHa];
    simpl; intros w e e' H.
  - replace (map e' xs) with (map e xs); [tauto |].
    apply map_ext_in; intros t Ht; apply H, existsb_exists.
    exists t; split; [assumption | apply Nat.eqb_refl].
  - tauto.
  - rewrite (IHa w e e'), (IHb w e e'); [tauto | |]; intros; apply H, orb_true_iff; auto.
  - rewrite (IHa w e e'), (IHb w e e'); [tauto | |]; intros; apply H, orb_true_iff; auto.
  - assert (Ea : forall v, fo v e a <-> fo v e' a)
      by (intros; apply IHa; intros; apply H, orb_true_iff; auto).
    assert (Eb : forall v, fo v e b <-> fo v e' b)
      by (intros; apply IHb; intros; apply H, orb_true_iff; auto).
    split; intros K v Hv Ha; apply Eb, K, Ea; auto.
  - assert (E : forall v d, fo v (upd e z d) a <-> fo v (upd e' z d) a).
    { intros v d; apply IHa; intros t Ht; unfold upd; destruct (Nat.eqb_spec t z); auto.
      apply H; destruct (Nat.eqb_spec z t); simpl; congruence. }
    split; intros K v Hv d; apply E; auto.
  - assert (E : forall v d, fo v (upd e z d) a <-> fo v (upd e' z d) a).
    { intros v d; apply IHa; intros t Ht; unfold upd; destruct (Nat.eqb_spec t z); auto.
      apply H; destruct (Nat.eqb_spec z t); simpl; congruence. }
    split; intros [d K]; exists d; apply E; auto.
Qed.

Lemma isub_not_free a : forall s t, ifree s a = false -> isub s t a = a.
Proof.
  induction a as [p xs| |a IHa b IHb|a IHa b IHb|a IHa b IHb|z a IHa|z a IHa];
    simpl; intros s t H; try reflexivity;
    try (apply orb_false_iff in H as [H1 H2]; rewrite IHa, IHb; auto; fail);
    try (destruct (z =? s); simpl in H; [reflexivity | rewrite IHa; auto]; fail).
  f_equal; rewrite <- (map_id xs) at 2; apply map_ext_in; intros z Hz.
  destruct (Nat.eqb_spec z s) as [-> |]; auto.
  rewrite <- not_true_iff_false in H; destruct H; apply existsb_exists.
  exists s; split; [assumption | apply Nat.eqb_refl].
Qed.

(** Substituting a variable amounts to changing the assignment. *)
Lemma fo_sub a : forall s t w e, iok s t a = true ->
  (fo w e (isub s t a) <-> fo w (upd e s (e t)) a).
Proof.
  assert (body : forall z a s t e v d,
    (forall w e, iok s t a = true -> (fo w e (isub s t a) <-> fo w (upd e s (e t)) a)) ->
    (z =? s) || negb (ifree s a) || negb (z =? t) && iok s t a = true ->
    (fo v (upd e z d) (if z =? s then a else isub s t a) <->
     fo v (upd (upd e s (e t)) z d) a)).
  { intros z b s t e v d IH H.
    destruct (Nat.eqb_spec z s) as [-> | Hzs]; simpl in H.
    - apply fo_ext; intros r _; unfold upd; destruct (r =? s); reflexivity.
    - destruct (ifree s b) eqn:F; simpl in H.
      + apply andb_true_iff in H as [H1 H2]; rewrite IH by assumption.
        apply fo_ext; intros r _; unfold upd.
        destruct (Nat.eqb_spec z t), (Nat.eqb_spec t z); try discriminate; try congruence.
        destruct (Nat.eqb_spec r s), (Nat.eqb_spec r z); congruence.
      + rewrite isub_not_free by assumption; apply fo_ext; intros r Hr; unfold upd.
        destruct (Nat.eqb_spec r s); [congruence | reflexivity]. }
  induction a as [p xs| |a IHa b IHb|a IHa b IHb|a IHa b IHb|z a IHa|z a IHa];
    intros s t w e H; simpl in H.
  - simpl; replace (map e _) with (map (upd e s (e t)) xs); [tauto |].
    rewrite map_map; apply map_ext; intros z; unfold upd; destruct (z =? s); reflexivity.
  - simpl; tauto.
  - apply andb_true_iff in H as [H1 H2]; simpl; rewrite IHa, IHb by assumption; tauto.
  - apply andb_true_iff in H as [H1 H2]; simpl; rewrite IHa, IHb by assumption; tauto.
  - apply andb_true_iff in H as [H1 H2]; simpl.
    split; intros K v Hv Ha; apply (IHb s t v e H2), K, (IHa s t v e H1); auto.
  - simpl; split; intros K v Hv d; apply body; auto.
  - simpl; split; intros [d K]; exists d; apply body; auto.
Qed.

(** Soundness of intuitionistic predicate logic. *)
Theorem soundness a : QInt a -> forall w e, fo w e a.
Proof.
  induction 1 as [a b|a b c|a b|a b|a b|a b|a b|a b c|a|z t a H|z a b H|z t a H|z a b H
                 |a b _ IH1 _ IH2|z a _ IH]; simpl; intros w e.
  - intros v _ Ha u Hu _; eapply fo_mono; eauto.
  - intros v _ H1 u Hu H2 r Hr Ha; apply (H1 r); eauto.
  - intros v _ Ha u Hu Hb; split; [eapply fo_mono; eauto | assumption].
  - tauto.
  - tauto.
  - auto.
  - auto.
  - intros v _ H1 u Hu H2 r Hr [Ha | Hb]; [apply H1 | apply H2]; eauto.
  - tauto.
  - intros v _ Ha; apply fo_sub; auto.
  - intros v _ H1 u Hu Hb r Hr d; apply (H1 r (R_trans _ _ _ Hu Hr) d r (R_refl r)).
    apply (fo_ext b r e).
    + intros q Hq; unfold upd; destruct (Nat.eqb_spec q z); congruence.
    + eapply fo_mono; [exact Hr | exact Hb].
  - intros v _ Ha; exists (e t); apply fo_sub; auto.
  - intros v _ H1 u Hu [d Ha]; apply (fo_ext b u e (upd e z d)).
    + intros q Hq; unfold upd; destruct (Nat.eqb_spec q z); congruence.
    + apply (H1 u Hu d u (R_refl u) Ha).
  - exact (IH1 w e w (R_refl w) (IH2 w e)).
  - intros v _ d; apply IH.
Qed.

End Semantics.

(* ------------------------------------------------------------------------------------ *)
(** * QInt does not prove Θ *)

(** The chain (nat, <=). The facts P0, Q0, P1, Q1, ... become true one after another. *)
Definition chain_val (w p : nat) (ds : list nat) : Prop :=
  match p, ds with
  | 0, [k] => 2 * k + 1 <= w
  | 1, [k] => 2 * k + 2 <= w
  | _, _ => False
  end.

Lemma chain_val_mono w v p ds : w <= v -> chain_val w p ds -> chain_val v p ds.
Proof. destruct p as [|[|p]], ds as [|k [|]]; simpl; lia. Qed.

Theorem not_QInt_Theta : ~ QInt Theta.
Proof.
  intros H.
  apply (soundness nat le chain_val le_n Nat.le_trans chain_val_mono _ H 0 (fun _ => 0) 0 (le_n 0)).
  split.
  - (* ∀x(Px → Qx) fails above every stage v: look at x = v in stage 2v + 1 *)
    intros v _ K.
    specialize (K v (le_n v) v (2 * v + 1)); cbn in K; lia.
  - (* ∀y(∀x(Px → Qx ∨ Py) → Py) fails above every stage v: look at y = v in stage 2v *)
    intros v _ K.
    specialize (K v (le_n v) v (2 * v)); cbn in K.
    assert (2 * v + 1 <= 2 * v); [|lia].
    enough (v + (v + 0) + 1 <= v + (v + 0)) by lia.
    apply K; [lia|]; intros; cbn in *; lia.
Qed.

(* ------------------------------------------------------------------------------------ *)
(** * QInt does not prove Θ₁ *)

(** The comb: the chain of worlds [spine n], and a maximal world [tooth k] above the
    worlds [spine 0], ..., [spine (2k)]. *)
Inductive comb := spine (n : nat) | tooth (k : nat).

Definition comb_le (u v : comb) : Prop :=
  match u, v with
  | spine m, spine n => m <= n
  | spine m, tooth k => m <= 2 * k
  | tooth j, tooth k => j = k
  | tooth _, spine _ => False
  end.

Lemma comb_refl w : comb_le w w.
Proof. destruct w; simpl; lia. Qed.

Lemma comb_trans u v w : comb_le u v -> comb_le v w -> comb_le u w.
Proof. destruct u, v, w; simpl; lia. Qed.

(** P k holds from [spine (2k + 2)] on, and in every tooth except [tooth k]. *)
Definition comb_val (w : comb) (p : nat) (ds : list nat) : Prop :=
  match w, p, ds with
  | spine n, 0, [k] => 2 * k + 2 <= n
  | tooth j, 0, [k] => k <> j
  | _, _, _ => False
  end.

Lemma comb_val_mono w v p ds : comb_le w v -> comb_val w p ds -> comb_val v p ds.
Proof.
  destruct w as [m|i], v as [n|j], p, ds as [|k [|]]; simpl; lia.
Qed.

Notation cfo := (fo comb comb_le comb_val).
Notation NNP z := (INeg (INeg (P z))).

(** On the spine, ~~Pz holds from stage 2k + 1 on, where k is the value of z. *)
Lemma nnp_spine n z e : cfo (spine n) e (NNP z) <-> 2 * e z + 1 <= n.
Proof.
  simpl; split.
  - intros H; destruct (le_lt_dec (2 * e z + 1) n) as [| Hn]; auto; exfalso.
    apply (H (tooth (e z))); [simpl; lia|].
    intros [m|j]; simpl; lia.
  - intros Hn [m|j]; simpl; intros Hv H.
    + apply (H (spine (m + 2 * e z + 2))); simpl; lia.
    + apply (H (tooth j)); simpl; lia.
Qed.

Lemma nnp_tooth j z e : cfo (tooth j) e (NNP z) <-> e z <> j.
Proof.
  simpl; split.
  - intros H Hj; apply (H (tooth j)); [reflexivity|].
    intros [m|i]; simpl; lia.
  - intros Hj [m|i]; simpl; intros Hv H; [contradiction|].
    apply (H (tooth i)); simpl; lia.
Qed.

Lemma gamma_tooth j e : cfo (tooth j) e Gamma.
Proof.
  intros [m|i] Hv d; [destruct Hv|]; intros [m|r] Hr; [destruct Hr|].
  intros H; apply nnp_tooth in H; exact H.
Qed.

Lemma gamma_spine n e : ~ cfo (spine n) e Gamma.
Proof.
  intros H.
  assert (K : 2 * n + 2 <= 2 * n + 1); [|lia].
  apply (H (spine n) (le_n n) n (spine (2 * n + 1))); [simpl; lia|].
  apply nnp_spine; cbn; lia.
Qed.

Theorem not_QInt_Theta1 : ~ QInt Theta1.
Proof.
  intros H.
  apply (gamma_spine 0 (fun _ => 0)).
  apply (soundness comb comb_le comb_val comb_refl comb_trans comb_val_mono _ H
           (spine 0) (fun _ => 0) (spine 0) (le_n 0)).
  intros [n|j] _ HY; [exfalso | apply gamma_tooth].
  (* the premise fails for y = n at the world [spine (2n)] *)
  destruct (HY (spine n) (le_n n) n (spine (2 * n))) as [K | K].
  - simpl; lia.
  - intros u Hu d t Ht Hx.
    destruct t as [t|i].
    + destruct u as [u|i]; [|destruct Ht].
      apply nnp_spine in Hx; cbn in Hx, Hu, Ht.
      destruct (le_lt_dec (2 * d + 2) t) as [L|L].
      * left; cbn; lia.
      * right; apply nnp_spine; cbn; lia.
    + left; apply nnp_tooth in Hx; exact Hx.
  - apply nnp_spine in K; cbn in K; lia.
  - exact (gamma_spine _ _ K).
Qed.

(* ------------------------------------------------------------------------------------ *)
(** * Derivations from hypotheses in QGrz *)

(** Only modus ponens may be applied to formulas that depend on hypotheses. *)
Inductive der (G : list mfml) : mfml -> Prop :=
| d_hyp a : In a G -> der G a
| d_thm a : QGrz a -> der G a
| d_mp a b : der G (MImp a b) -> der G a -> der G b.

(** The deduction theorem. *)
Lemma d_intro G a b : der (a :: G) b -> der G (MImp a b).
Proof.
  induction 1 as [b [-> | H] | b H | b c _ IH1 _ IH2].
  - exact (d_mp _ _ _ (d_mp _ _ _ (d_thm _ _ (m_s b (MImp b b) b)) (d_thm _ _ (m_k b (MImp b b))))
                (d_thm _ _ (m_k b b))).
  - exact (d_mp _ _ _ (d_thm _ _ (m_k b a)) (d_hyp _ _ H)).
  - exact (d_mp _ _ _ (d_thm _ _ (m_k b a)) (d_thm _ _ H)).
  - exact (d_mp _ _ _ (d_mp _ _ _ (d_thm _ _ (m_s a b c)) IH1) IH2).
Qed.

Lemma d_closed a : der [] a -> QGrz a.
Proof. induction 1 as [? [] | | ]; [assumption | eapply m_mp; eauto]. Qed.

Lemma d_weak G G' a : incl G G' -> der G a -> der G' a.
Proof.
  intros HG; induction 1; [apply d_hyp, HG | apply d_thm | eapply d_mp]; eauto.
Qed.

(** Discharge a derivation from one more hypothesis, in a possibly larger context. *)
Lemma d_cut G G' a b : der (a :: G) b -> incl G G' -> der G' a -> der G' b.
Proof. intros H HG; apply d_mp, (d_weak G), d_intro; assumption. Qed.

Definition boxed (a : mfml) : bool := match a with MBox _ => true | _ => false end.

(** Necessitation, if all hypotheses are boxed. *)
Lemma d_nec G a : forallb boxed G = true -> der G a -> der G (MBox a).
Proof.
  intros HG; induction 1 as [a H | a H | a b _ IH1 _ IH2].
  - assert (B : boxed a = true) by (eapply forallb_forall in HG; eauto).
    destruct a; try discriminate.
    exact (d_mp _ _ _ (d_thm _ _ (m_box4 _)) (d_hyp _ _ H)).
  - apply d_thm, m_nec, H.
  - exact (d_mp _ _ _ (d_mp _ _ _ (d_thm _ _ (m_boxK _ _)) IH1) IH2).
Qed.

Lemma d_unbox G a : der G (MBox a) -> der G a.
Proof. apply d_mp, d_thm, m_boxT. Qed.

(** Generalization over a variable that is not free in the hypotheses. *)
Lemma d_gen z G : forall a, forallb (fun b => negb (mfree z b)) G = true ->
  der G a -> der G (MAll z a).
Proof.
  induction G as [| g G IH]; intros a HG H.
  - apply d_thm, m_gen, d_closed, H.
  - simpl in HG; apply andb_true_iff in HG as [Hg HG].
    apply (d_mp _ g); [| apply d_hyp; left; reflexivity].
    apply (d_weak G); [intros b Hb; right; exact Hb|].
    apply (d_mp _ (MAll z (MImp g a))); [apply d_thm, m_allD, negb_true_iff, Hg|].
    apply IH, d_intro; assumption.
Qed.

(** Instantiate a universal formula with its own variable. *)
Lemma d_allE G z a : msub z z a = a -> mok z z a = true -> der G (MAll z a) -> der G a.
Proof. intros E H; rewrite <- E at 2; apply d_mp, d_thm, m_allE, H. Qed.

Lemma d_exI G z a : msub z z a = a -> mok z z a = true -> der G a -> der G (MEx z a).
Proof. intros E H; rewrite <- E at 1; apply d_mp, d_thm, m_exI, H. Qed.

Lemma d_exE G z a b : mfree z b = false -> forallb (fun c => negb (mfree z c)) G = true ->
  der G (MEx z a) -> der (a :: G) b -> der G b.
Proof.
  intros Hb HG H1 H2; refine (d_mp _ _ _ (d_mp _ _ _ (d_thm _ _ (m_exD z a b Hb)) _) H1).
  apply d_gen, d_intro; assumption.
Qed.

Lemma d_andI G a b : der G a -> der G b -> der G (MAnd a b).
Proof. intros Ha Hb; exact (d_mp _ _ _ (d_mp _ _ _ (d_thm _ _ (m_andI a b)) Ha) Hb). Qed.

Lemma d_andL G a b : der G (MAnd a b) -> der G a.
Proof. apply d_mp, d_thm, m_andL. Qed.

Lemma d_andR G a b : der G (MAnd a b) -> der G b.
Proof. apply d_mp, d_thm, m_andR. Qed.

Lemma d_orL G a b : der G a -> der G (MOr a b).
Proof. apply d_mp, d_thm, m_orL. Qed.

Lemma d_orR G a b : der G b -> der G (MOr a b).
Proof. apply d_mp, d_thm, m_orR. Qed.

Lemma d_orE G a b c : der G (MOr a b) -> der (a :: G) c -> der (b :: G) c -> der G c.
Proof.
  intros H H1 H2; refine (d_mp _ _ _ (d_mp _ _ _ (d_mp _ _ _ (d_thm _ _ (m_orE a b c)) _) _) H);
    apply d_intro; assumption.
Qed.

(** Proof by contradiction. *)
Lemma d_contra G a : der (MNeg a :: G) MBot -> der G a.
Proof. intros H; exact (d_mp _ _ _ (d_thm _ _ (m_dne a)) (d_intro _ _ _ H)). Qed.

Lemma d_exfalso G a : der G MBot -> der G a.
Proof. intros H; apply d_contra, (d_weak G); [intros b; right; assumption | exact H]. Qed.

Lemma d_grz G a : der G (MBox (MImp (MBox (MImp a (MBox a))) a)) -> der G a.
Proof. apply d_mp, d_thm, m_grz. Qed.

(** Use a hypothesis. *)
Ltac hyp := apply d_hyp; simpl; tauto.
(** The context on the left is contained in the one on the right. *)
Ltac sub := intros ? H; simpl in *; tauto.
(** Prove [MBox (MAll z (MBox (MImp a b)))], the translation of a formula [∀z(a → b)]. *)
Ltac boxall := apply d_nec; [reflexivity|]; apply d_gen; [reflexivity|];
               apply d_nec; [reflexivity|]; apply d_intro.

(* ------------------------------------------------------------------------------------ *)
(** * QGrz proves T Θ *)

Notation p z := (MBox (MAt 0 [z])).
Notation q z := (MBox (MAt 1 [z])).

(** The sentence A = ∃x(p x ∧ ~q x), the only one for which Grzegorczyk's axiom is used. *)
Definition A := MEx x (MAnd (p x) (MNeg (q x))).
Definition X := MBox (MAll x (MBox (MImp (p x) (q x)))).
Definition D := MBox (MAll x (MBox (MImp (p x) (MOr (q x) (p y))))).
Definition Y := MBox (MAll y (MBox (MImp D (p y)))).

Lemma T_Theta : T Theta = MBox (MNeg (MAnd (MBox (MNeg X)) (MBox (MNeg Y)))).
Proof. reflexivity. Qed.

(** Step 1: □~X and □~A are contradictory. *)
Lemma step1 : der [MBox (MNeg A); MBox (MNeg X)] MBot.
Proof.
  apply (d_mp _ X); [apply d_unbox; hyp|]. unfold X at 1; boxall. apply d_contra.
  apply (d_mp _ A); [apply d_unbox; hyp|].
  apply d_exI; [reflexivity | reflexivity | apply d_andI; hyp].
Qed.

(** Step 2: □~Y and □A are contradictory. *)
Lemma step2 : der [MBox A; MBox (MNeg Y)] MBot.
Proof.
  apply (d_mp _ Y); [apply d_unbox; hyp|]. unfold Y at 1; boxall. apply d_contra.
  apply (d_exE _ x (MAnd (p x) (MNeg (q x)))); [reflexivity | reflexivity | |].
  { apply d_unbox; hyp. }
  apply (d_orE _ (q x) (p y)).
  - apply (d_mp _ (p x)); [| apply (d_andL _ _ (MNeg (q x))); hyp].
    apply d_unbox, (d_allE _ x); [reflexivity | reflexivity |].
    apply d_unbox; hyp.
  - apply (d_mp _ (q x)); [apply (d_andR _ (p x)); hyp | hyp].
  - apply (d_mp _ (p y)); hyp.
Qed.

(** Steps 3 and 4: □~X and □~Y are contradictory, by Grzegorczyk's axiom for A. *)
Lemma core : der [MBox (MNeg X); MBox (MNeg Y)] MBot.
Proof.
  assert (H3 : der [MBox (MImp A (MBox A)); MBox (MNeg X); MBox (MNeg Y)] MBot).
  { apply (d_cut _ _ _ _ step1); [sub|]. apply d_nec; [reflexivity|]. apply d_intro.
    apply (d_cut _ _ _ _ step2); [sub|]. apply (d_mp _ A); [apply d_unbox|]; hyp. }
  apply (d_cut _ _ _ _ step2); [sub|]. apply d_nec; [reflexivity|].
  apply d_grz, d_nec; [reflexivity|]. apply d_intro, d_exfalso, H3.
Qed.

Theorem QGrz_T_Theta : QGrz (T Theta).
Proof.
  rewrite T_Theta; apply m_nec, d_closed, d_intro.
  apply (d_mp _ (MBox (MNeg Y))); [| apply (d_andR _ (MBox (MNeg X))); hyp].
  apply (d_mp _ (MBox (MNeg X))); [| apply (d_andL _ _ (MBox (MNeg Y))); hyp].
  apply (d_weak []); [intros ? [] |]. apply d_intro, d_intro.
  apply (d_weak [MBox (MNeg X); MBox (MNeg Y)]); [sub | exact core].
Qed.

(* ------------------------------------------------------------------------------------ *)
(** * QGrz proves T Θ₁ *)

(** The translations of ~~Pz, of Γ, and of the parts of Θ₁. *)
Notation m z := (MBox (MNeg (MBox (MNeg (p z))))).
Definition g := MBox (MAll x (MBox (MImp (m x) (p x)))).
Definition D1 := MBox (MAll x (MBox (MImp (m x) (MOr (p x) (m y))))).
Definition Y1 := MBox (MAll y (MBox (MImp D1 (MOr (m y) g)))).
Definition A1 := MEx x (MAnd (m x) (MNeg (p x))).

(** The sentence B = g ∨ A₁, the only one for which Grzegorczyk's axiom is used. *)
Definition B := MOr g A1.

Lemma T_Theta1 : T Theta1 = MBox (MImp (MBox (MImp Y1 g)) g).
Proof. reflexivity. Qed.

(** Step 1: □~A₁ gives g. *)
Lemma step1' : der [MBox (MNeg A1)] g.
Proof.
  unfold g; boxall. apply d_contra. apply (d_mp _ A1); [apply d_unbox; hyp|].
  apply d_exI; [reflexivity | reflexivity | apply d_andI; hyp].
Qed.

Lemma not_both : der [g; A1] MBot.
Proof.
  apply (d_exE _ x (MAnd (m x) (MNeg (p x)))); [reflexivity | reflexivity | hyp |].
  apply (d_mp _ (p x)); [apply (d_andR _ (m x)); hyp|].
  apply (d_mp _ (m x)); [| apply (d_andL _ _ (MNeg (p x))); hyp].
  apply d_unbox, (d_allE _ x); [reflexivity | reflexivity |]. apply d_unbox; hyp.
Qed.

(** Step 2: □B and □(Y₁ → g) give g. *)
Lemma step2' : der [MBox B; MBox (MImp Y1 g)] g.
Proof.
  apply (d_mp _ Y1); [apply d_unbox; hyp|]. unfold Y1 at 1; boxall.
  apply (d_orE _ g A1); [apply d_unbox; hyp | apply d_orR; hyp | apply d_orL].
  apply (d_exE _ x (MAnd (m x) (MNeg (p x)))); [reflexivity | reflexivity | hyp |].
  apply (d_orE _ (p x) (m y)); [| | hyp].
  - apply (d_mp _ (m x)); [| apply (d_andL _ _ (MNeg (p x))); hyp].
    apply d_unbox, (d_allE _ x); [reflexivity | reflexivity |]. apply d_unbox; hyp.
  - apply d_exfalso, (d_mp _ (p x)); [apply (d_andR _ (m x)); hyp | hyp].
Qed.

(** Steps 3 and 4: □(Y₁ → g) gives g, by Grzegorczyk's axiom for B. *)
Lemma core' : der [MBox (MImp Y1 g)] g.
Proof.
  apply (d_cut _ _ _ _ step2'); [sub|]. apply d_nec; [reflexivity|].
  apply d_grz, d_nec; [reflexivity|]. apply d_intro, d_orL.
  apply (d_cut _ _ _ _ step1'); [sub|]. apply d_nec; [reflexivity|]. apply d_intro.
  apply (d_cut _ _ _ _ not_both); [sub|].
  apply (d_cut _ _ _ _ step2'); [sub|].
  apply (d_mp _ B); [apply d_unbox; hyp | apply d_orR; hyp].
Qed.

Theorem QGrz_T_Theta1 : QGrz (T Theta1).
Proof. rewrite T_Theta1; apply m_nec, d_closed, d_intro, core'. Qed.

(* ------------------------------------------------------------------------------------ *)
(** * Main theorem *)

(** QGrz is not a modal companion of QInt. *)
Theorem main :
  (QGrz (T Theta) /\ ~ QInt Theta) /\ (QGrz (T Theta1) /\ ~ QInt Theta1).
Proof.
  exact (conj (conj QGrz_T_Theta not_QInt_Theta) (conj QGrz_T_Theta1 not_QInt_Theta1)).
Qed.

Corollary not_modal_companion : ~ forall a, QInt a <-> QGrz (T a).
Proof. intros H; apply not_QInt_Theta, H, QGrz_T_Theta. Qed.

Print Assumptions main.
