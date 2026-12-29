import QGrzCompanion.Syntax

/-!
# Two Kripke countermodels

Both models have the constant domain `Nat`.

* `chain` is the frame `(Nat, ≤)`. It is linear, so it validates `QLC.CD`, and it refutes `Θ`.
* `comb` is the same chain with a maximal world `tooth k` above the worlds `0, …, 2k`.
  It refutes `Θ₁`.
-/

namespace QGrzCompanion

universe u

/-- The assignment that sends the variable `0` to `d` and shifts `e` by one. -/
def cons {α : Type u} (d : α) (e : Nat → α) : Nat → α
  | 0 => d
  | n + 1 => e n

theorem cons_up {α : Type u} (f : Nat → Nat) (d : α) (e : Nat → α) :
    (fun n => cons d e (up f n)) = cons d (fun n => e (f n)) := by
  funext n; cases n <;> rfl

theorem cons_inst {α : Type u} (t : Nat) (e : Nat → α) :
    (fun n => e (inst t n)) = cons (e t) e := by
  funext n; cases n <;> rfl

/-- An intuitionistic Kripke frame: a reflexive and transitive relation. -/
structure Frame where
  W : Type
  R : W → W → Prop
  refl : ∀ w, R w w
  trans : ∀ {u v w}, R u v → R v w → R u w

/-- A valuation says which atoms hold at which world. -/
abbrev Frame.Val (F : Frame) := F.W → Nat → List Nat → Prop

/-- Forcing in the Kripke model given by `F` and `V`, with constant domain `Nat`. -/
def Forces (F : Frame) (V : F.Val) : F.W → (Nat → Nat) → IFml → Prop
  | w, e, .atom p xs => V w p (xs.map e)
  | _, _, .bot => False
  | w, e, .and a b => Forces F V w e a ∧ Forces F V w e b
  | w, e, .or a b => Forces F V w e a ∨ Forces F V w e b
  | w, e, .imp a b => ∀ v, F.R w v → Forces F V v e a → Forces F V v e b
  | w, e, .all a => ∀ v, F.R w v → ∀ d, Forces F V v (cons d e) a
  | w, e, .ex a => ∃ d, Forces F V w (cons d e) a

/-- Atoms stay true when we move up. -/
def Persistent (F : Frame) (V : F.Val) : Prop :=
  ∀ w v p xs, F.R w v → V w p xs → V v p xs

/-- `a` is valid on the frame `F` with constant domain `Nat`. -/
def ValidOn (F : Frame) (a : IFml) : Prop :=
  ∀ V, Persistent F V → ∀ w e, Forces F V w e a

variable {F : Frame} {V : F.Val}

theorem Forces.mono (hV : Persistent F V) :
    ∀ (a : IFml) {w v e}, F.R w v → Forces F V w e a → Forces F V v e a
  | .atom _ _, _, _, _, h, H => hV _ _ _ _ h H
  | .bot, _, _, _, _, H => H
  | .and a b, _, _, _, h, H => ⟨mono hV a h H.1, mono hV b h H.2⟩
  | .or a b, _, _, _, h, H => H.imp (mono hV a h) (mono hV b h)
  | .imp _ _, _, _, _, h, H => fun u hu => H u (F.trans h hu)
  | .all _, _, _, _, h, H => fun u hu => H u (F.trans h hu)
  | .ex a, _, _, _, h, ⟨d, H⟩ => ⟨d, mono hV a h H⟩

theorem forces_ren : ∀ (a : IFml) (f : Nat → Nat) (w e),
    Forces F V w e (a.ren f) ↔ Forces F V w (fun n => e (f n)) a
  | .atom p xs, f, w, e => by simp only [IFml.ren, Forces, List.map_map]; exact Iff.rfl
  | .bot, _, _, _ => Iff.rfl
  | .and a b, f, w, e => and_congr (forces_ren a f w e) (forces_ren b f w e)
  | .or a b, f, w, e => or_congr (forces_ren a f w e) (forces_ren b f w e)
  | .imp a b, f, w, e =>
      forall_congr' fun v => imp_congr Iff.rfl (imp_congr (forces_ren a f v e) (forces_ren b f v e))
  | .all a, f, w, e => by
      refine forall_congr' fun v => imp_congr Iff.rfl (forall_congr' fun d => ?_)
      have := forces_ren a (up f) v (cons d e)
      rwa [cons_up] at this
  | .ex a, f, w, e => by
      refine exists_congr fun d => ?_
      have := forces_ren a (up f) w (cons d e)
      rwa [cons_up] at this

/-- **Soundness.** If the extra axioms are valid on `F`, then all theorems are. -/
theorem soundness {Ax : IFml → Prop} (hAx : ∀ a, Ax a → ValidOn F a) {a} (h : IPrf Ax a) :
    ValidOn F a := by
  intro V hV
  induction h with
  | extra h => exact hAx _ h V hV
  | k a b => exact fun w e v _ ha u hu _ => ha.mono hV a hu
  | s a b c =>
    exact fun w e v _ h1 u hu h2 x hx ha =>
      h1 x (F.trans hu hx) ha x (F.refl x) (h2 x hx ha)
  | andI a b => exact fun w e v _ ha u hu hb => ⟨ha.mono hV a hu, hb⟩
  | andL a b => exact fun w e v _ h => h.1
  | andR a b => exact fun w e v _ h => h.2
  | orL a b => exact fun w e v _ h => .inl h
  | orR a b => exact fun w e v _ h => .inr h
  | orE a b c =>
    exact fun w e v _ h1 u hu h2 x hx h => h.elim (h1 x (F.trans hu hx)) (h2 x hx)
  | botE a => exact fun w e v _ h => h.elim
  | allE a t =>
    intro w e v _ h
    rw [forces_ren, cons_inst]; exact h v (F.refl v) (e t)
  | allD a b =>
    intro w e v _ h u hu hb x hx d
    exact h x (F.trans hu hx) d x (F.refl x) ((forces_ren b Nat.succ x _).2 (hb.mono hV b hx))
  | exI a t =>
    intro w e v _ h
    rw [forces_ren, cons_inst] at h; exact ⟨e t, h⟩
  | exD a b =>
    intro w e v _ h u hu ⟨d, ha⟩
    exact (forces_ren b Nat.succ u _).1 (h u hu d u (F.refl u) ha)
  | mp _ _ ih1 ih2 => exact fun w e => ih1 w e w (F.refl w) (ih2 w e)
  | gen _ ih => exact fun w e v _ d => ih v _

/-- Linear frames with constant domains validate the axioms of `QLC.CD`. -/
theorem linCD_valid (lin : ∀ u v, F.R u v ∨ F.R v u) : ∀ a, LinCD a → ValidOn F a := by
  intro _ h V hV w e
  cases h with
  | lin a b =>
    by_cases H : Forces F V w e (.imp a b)
    · exact .inl H
    · refine .inr fun v _ hb => Classical.byContradiction fun hna => H fun x _ hax => ?_
      rcases lin v x with h | h
      · exact hb.mono hV b h
      · exact absurd (hax.mono hV a h) hna
  | cd a b =>
    intro v _ H
    by_cases hb : Forces F V v e b
    · exact .inr hb
    · refine .inl fun u hu d => ?_
      rcases H v (F.refl v) d with h | h
      · exact h.mono hV a hu
      · exact absurd ((forces_ren b Nat.succ v _).1 h) hb

/-! ## The chain refutes `Θ` -/

/-- The frame `(Nat, ≤)`. -/
def chain : Frame := ⟨Nat, (· ≤ ·), Nat.le_refl, Nat.le_trans⟩

/-- The facts `P0, Q0, P1, Q1, …` become true one after another: `P k` holds from stage
`2k + 1` on, and `Q k` from stage `2k + 2` on. -/
def chainVal : chain.Val
  | w, 0, [k] => 2 * k + 1 ≤ w
  | w, 1, [k] => 2 * k + 2 ≤ w
  | _, _, _ => False

theorem chainVal_persistent : Persistent chain chainVal := by
  intro (w : Nat) (v : Nat) p xs (h : w ≤ v) H
  match p, xs, H with
  | 0, [k], (H : 2 * k + 1 ≤ w) => exact Nat.le_trans H h
  | 1, [k], (H : 2 * k + 2 ≤ w) => exact Nat.le_trans H h

/-- `Θ` is forced at no stage. -/
theorem chain_refutes_Theta (w e) : ¬ Forces chain chainVal w e Theta := by
  intro H
  refine H w (Nat.le_refl w) ⟨?_, ?_⟩
  · -- `∀x(Px → Qx)` fails above every stage `v`: look at `x = v` in stage `2v + 1`.
    intro (v : Nat) _ h
    have : 2 * v + 2 ≤ 2 * v + 1 :=
      h v (Nat.le_refl v) v (2 * v + 1 : Nat) (show v ≤ 2 * v + 1 by omega)
        (show 2 * v + 1 ≤ 2 * v + 1 from Nat.le_refl _)
    omega
  · -- `∀y(∀x(Px → Qx ∨ Py) → Py)` fails above every stage `v`: look at `y = v` in stage `2v`.
    intro (v : Nat) _ h
    have : 2 * v + 1 ≤ 2 * v := by
      refine h v (Nat.le_refl v) v (2 * v : Nat) (show v ≤ 2 * v by omega) ?_
      intro (u : Nat) (hu : 2 * v ≤ u) x (z : Nat) (hz : u ≤ z) (hP : 2 * x + 1 ≤ z)
      show 2 * x + 2 ≤ z ∨ 2 * v + 1 ≤ z
      omega
    omega

theorem not_validOn_chain : ¬ ValidOn chain Theta :=
  fun h => chain_refutes_Theta (0 : Nat) id (h _ chainVal_persistent (0 : Nat) id)

/-- `QLC.CD` is sound for the chain. -/
theorem qlccd_validOn_chain {a} (h : QLCCD a) : ValidOn chain a :=
  soundness (linCD_valid Nat.le_total) h

/-- `QInt` is sound for every frame. -/
theorem qint_validOn {a} (h : QInt a) (F : Frame) : ValidOn F a :=
  soundness (fun _ h => h.elim) h

/-! ## The comb refutes `Θ₁` -/

/-- The worlds of the comb. -/
inductive Comb where
  | spine (n : Nat)
  | tooth (k : Nat)

/-- The spine is the chain, and `tooth k` is a maximal world above `spine 0, …, spine (2k)`. -/
def Comb.R : Comb → Comb → Prop
  | .spine m, .spine n => m ≤ n
  | .spine m, .tooth k => m ≤ 2 * k
  | .tooth j, .tooth k => j = k
  | .tooth _, .spine _ => False

/-- The comb as a Kripke frame. -/
def comb : Frame where
  W := Comb
  R := Comb.R
  refl w := by cases w <;> simp [Comb.R]
  trans {u v w} h1 h2 := by
    cases u <;> cases v <;> cases w <;> simp only [Comb.R] at * <;> omega

/-- `P k` holds from `spine (2k + 2)` on, and in every tooth except `tooth k`. So `¬¬P k`
holds from `spine (2k + 1)` on. -/
def combVal : comb.Val
  | .spine n, 0, [k] => 2 * k + 2 ≤ n
  | .tooth j, 0, [k] => k ≠ j
  | _, _, _ => False

theorem combVal_persistent : Persistent comb combVal := by
  intro w v p xs h H
  match w, v, p, xs, h, H with
  | .spine m, .spine n, 0, [k], (h : m ≤ n), (H : 2 * k + 2 ≤ m) => exact Nat.le_trans H h
  | .spine m, .tooth j, 0, [k], (h : m ≤ 2 * j), (H : 2 * k + 2 ≤ m) =>
    show k ≠ j
    omega
  | .tooth i, .tooth j, 0, [k], (h : i = j), (H : k ≠ i) => exact h ▸ H

/-- `¬¬P x` on the spine. -/
theorem nnp_spine (n i : Nat) (e : Nat → Nat) :
    Forces comb combVal (.spine n) e (NNP i) ↔ 2 * e i + 1 ≤ n := by
  constructor
  · intro h
    refine Classical.byContradiction fun hn => ?_
    -- otherwise `tooth (e i)` lies above, and there `P (e i)` fails for good
    refine h (.tooth (e i)) (show n ≤ 2 * e i by omega) fun v hv hP => ?_
    cases v with
    | spine m => exact hv
    | tooth j => exact hP (show e i = j from hv)
  · intro hn v hv h
    cases v with
    | spine m =>
      have hv : n ≤ m := hv
      exact h (.spine (m + 2 * e i + 2)) (show m ≤ m + 2 * e i + 2 by omega)
        (show 2 * e i + 2 ≤ m + 2 * e i + 2 by omega)
    | tooth j =>
      have hv : n ≤ 2 * j := hv
      exact h (.tooth j) (show j = j from rfl) (show e i ≠ j by omega)

/-- In a tooth `¬¬P x` and `P x` are the same. -/
theorem nnp_tooth (j i : Nat) (e : Nat → Nat) :
    Forces comb combVal (.tooth j) e (NNP i) ↔ e i ≠ j := by
  constructor
  · intro h hj
    refine h (.tooth j) (show j = j from rfl) fun v hv hP => ?_
    cases v with
    | spine m => exact hv
    | tooth j' => exact hP (hj.trans hv)
  · intro hj v hv h
    cases v with
    | spine m => exact hv
    | tooth j' =>
      have hv : j = j' := hv
      exact h (.tooth j') (show j' = j' from rfl) (show e i ≠ j' from hv ▸ hj)

/-- `Γ` holds in every tooth. -/
theorem gamma_tooth (j : Nat) (e : Nat → Nat) : Forces comb combVal (.tooth j) e Gamma := by
  intro v hv d z hz h
  cases v with
  | spine m => exact hv.elim
  | tooth j' =>
    cases z with
    | spine m => exact hz.elim
    | tooth j'' => exact (nnp_tooth j'' 0 _).1 h

/-- `Γ` holds nowhere on the spine. -/
theorem gamma_spine (n : Nat) (e : Nat → Nat) : ¬ Forces comb combVal (.spine n) e Gamma := by
  intro h
  have : 2 * n + 2 ≤ 2 * n + 1 :=
    h (.spine n) (Nat.le_refl n) n (.spine (2 * n + 1)) (show n ≤ 2 * n + 1 by omega)
      ((nnp_spine _ 0 _).2 (show 2 * n + 1 ≤ 2 * n + 1 from Nat.le_refl _))
  omega

/-- `Θ₁` fails at the root of the comb. -/
theorem comb_refutes_Theta1 (e) : ¬ Forces comb combVal (.spine 0) e Theta1 := by
  intro H
  refine gamma_spine 0 e (H (.spine 0) (Nat.le_refl 0) fun v _ hY => ?_)
  cases v with
  | tooth j => exact gamma_tooth j e
  | spine n =>
    exfalso
    -- The premise fails for `y = n` at the world `spine (2n)`.
    have := hY (.spine n) (Nat.le_refl n) n (.spine (2 * n)) (show n ≤ 2 * n by omega) ?_
    · rcases this with h | h
      · have : 2 * n + 1 ≤ 2 * n := (nnp_spine _ 0 _).1 h
        omega
      · exact gamma_spine _ _ h
    · intro u hu x z hz hx
      cases u with
      | tooth j =>
        cases z with
        | spine m => exact hz.elim
        | tooth j' => exact .inl ((nnp_tooth j' 0 _).1 hx)
      | spine u =>
        have hu : 2 * n ≤ u := hu
        cases z with
        | tooth j' => exact .inl ((nnp_tooth j' 0 _).1 hx)
        | spine z =>
          have hz : u ≤ z := hz
          have hx : 2 * x + 1 ≤ z := (nnp_spine _ 0 _).1 hx
          by_cases h : 2 * x + 2 ≤ z
          · exact .inl h
          · exact .inr ((nnp_spine _ 1 _).2 (show 2 * n + 1 ≤ z by omega))

theorem not_validOn_comb : ¬ ValidOn comb Theta1 :=
  fun h => comb_refutes_Theta1 id (h _ combVal_persistent _ id)

end QGrzCompanion
