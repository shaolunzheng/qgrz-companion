import QGrzCompanion.Kripke
import QGrzCompanion.Bundles
import QGrzCompanion.Canonical

/-!
# Checks on the definitions

These results are not needed for the main theorems. The first two show that the calculi `QS4`
and `QGrz` of this development are not degenerate.

* `QS4` is sound for all frames, so it does not prove the translations of `Θ` and `Θ₁`.
  Grzegorczyk's axiom is really needed.
* `QGrz` is sound for frames without infinite strictly ascending chains. In particular it is
  consistent and does not prove the translation of `P ∨ ¬P`.
* `QS4` does not prove the axiom of `QLKur`, so `QLKur` is a proper extension.
* `QInt` is not sound for Kripke bundles if equal parameters may turn into different
  individuals. By `Bundle.valid_of_qint` it is sound if they have to stay equal.
-/

namespace QGrzCompanion

variable {F : Frame} {V : F.Val}

/-- Truth of modal formulas in the Kripke model given by `F` and `V`, with constant domain
`Nat`. -/
def Sat (F : Frame) (V : F.Val) : F.W → (Nat → Nat) → MFml → Prop
  | w, e, .atom p xs => V w p (xs.map e)
  | _, _, .bot => False
  | w, e, .and a b => Sat F V w e a ∧ Sat F V w e b
  | w, e, .or a b => Sat F V w e a ∨ Sat F V w e b
  | w, e, .imp a b => Sat F V w e a → Sat F V w e b
  | w, e, .all a => ∀ d, Sat F V w (cons d e) a
  | w, e, .ex a => ∃ d, Sat F V w (cons d e) a
  | w, e, .box a => ∀ v, F.R w v → Sat F V v e a

theorem sat_ren : ∀ (a : MFml) (f : Nat → Nat) (w e),
    Sat F V w e (a.ren f) ↔ Sat F V w (fun n => e (f n)) a
  | .atom p xs, f, w, e => by simp only [MFml.ren, Sat, List.map_map]; exact Iff.rfl
  | .bot, _, _, _ => Iff.rfl
  | .and a b, f, w, e => and_congr (sat_ren a f w e) (sat_ren b f w e)
  | .or a b, f, w, e => or_congr (sat_ren a f w e) (sat_ren b f w e)
  | .imp a b, f, w, e => imp_congr (sat_ren a f w e) (sat_ren b f w e)
  | .all a, f, w, e => by
      refine forall_congr' fun d => ?_
      have := sat_ren a (up f) w (cons d e)
      rwa [cons_up] at this
  | .ex a, f, w, e => by
      refine exists_congr fun d => ?_
      have := sat_ren a (up f) w (cons d e)
      rwa [cons_up] at this
  | .box a, f, w, e => forall_congr' fun v => imp_congr Iff.rfl (sat_ren a f v e)

/-- If the extra axioms hold in the model, then all theorems do. -/
theorem sat_of_prf {Ax : MFml → Prop} (hAx : ∀ a, Ax a → ∀ w e, Sat F V w e a) {a}
    (h : MPrf Ax a) : ∀ w e, Sat F V w e a := by
  induction h with
  | extra h => exact hAx _ h
  | k a b => exact fun w e ha _ => ha
  | s a b c => exact fun w e h1 h2 h => h1 h (h2 h)
  | andI a b => exact fun w e ha hb => ⟨ha, hb⟩
  | andL a b => exact fun w e h => h.1
  | andR a b => exact fun w e h => h.2
  | orL a b => exact fun w e h => .inl h
  | orR a b => exact fun w e h => .inr h
  | orE a b c => exact fun w e h1 h2 h => h.elim h1 h2
  | dne a => exact fun w e h => Classical.byContradiction h
  | allE a t => intro w e h; rw [sat_ren, cons_inst]; exact h (e t)
  | allD a b => exact fun w e h hb d => h d ((sat_ren b Nat.succ w _).2 hb)
  | exI a t => intro w e h; rw [sat_ren, cons_inst] at h; exact ⟨e t, h⟩
  | exD a b => exact fun w e h ⟨d, ha⟩ => (sat_ren b Nat.succ w _).1 (h d ha)
  | boxK a b => exact fun w e h1 h2 v hv => h1 v hv (h2 v hv)
  | boxT a => exact fun w e h => h w (F.refl w)
  | box4 a => exact fun w e h v hv u hu => h u (F.trans hv hu)
  | mp _ _ ih1 ih2 => exact fun w e => ih1 w e (ih2 w e)
  | gen _ ih => exact fun w e d => ih w _
  | nec _ ih => exact fun w e v _ => ih v e

/-- `T a` is true in the modal sense exactly where `a` is forced. -/
theorem sat_T (hV : Persistent F V) :
    ∀ (a : IFml) (w e), Sat F V w e (T a) ↔ Forces F V w e a
  | .atom p _, w, _ => ⟨fun h => h w (F.refl w), fun h v hv => hV w v p _ hv h⟩
  | .bot, _, _ => Iff.rfl
  | .and a b, w, e => and_congr (sat_T hV a w e) (sat_T hV b w e)
  | .or a b, w, e => or_congr (sat_T hV a w e) (sat_T hV b w e)
  | .imp a b, _, e =>
      forall_congr' fun v => imp_congr Iff.rfl (imp_congr (sat_T hV a v e) (sat_T hV b v e))
  | .all a, _, _ =>
      forall_congr' fun v => imp_congr Iff.rfl (forall_congr' fun _ => sat_T hV a v _)
  | .ex a, w, _ => exists_congr fun _ => sat_T hV a w _

theorem validOn_of_qs4 {a : IFml} (h : QS4 (T a)) (F : Frame) : ValidOn F a :=
  fun _ hV w e => (sat_T hV a w e).1 (sat_of_prf (fun _ h => h.elim) h w e)

/-- `QS4` does not prove the translation of `Θ`. -/
theorem not_qs4_Theta : ¬ QS4 (T Theta) := fun h => not_validOn_chain (validOn_of_qs4 h chain)

/-- `QS4` does not prove the translation of `Θ₁`. -/
theorem not_qs4_Theta1 : ¬ QS4 (T Theta1) := fun h => not_validOn_comb (validOn_of_qs4 h comb)

/-- `QS4` does not prove the axiom of `QLKur`. On the chain let `P k` be true from stage `k + 1`
on. Then every individual gets `P` for ever, but at no stage all individuals have it. -/
theorem not_qs4_lkur : ¬ QS4 (lkur (.atom 0 [0])) := by
  intro h
  let V : chain.Val := fun w _ xs => ∀ x, x ∈ xs → x < w
  have H := sat_of_prf (F := chain) (V := V) (fun _ h => h.elim) h (0 : Nat) id
  refine H ?_ ?_
  · intro (n : Nat) _ d h'
    refine h' (n + d + 1 : Nat) (show n ≤ n + d + 1 by omega) fun (m : Nat) (hm : n + d + 1 ≤ m) x hx => ?_
    have : x = d := by simpa [cons] using hx
    show x < m
    omega
  · intro (n : Nat) _ h'
    exact Nat.lt_irrefl n (h' n n (by simp [cons]))

/-! ## Noetherian frames -/

/-- There is no infinite strictly ascending chain of worlds. -/
def Frame.Noetherian (F : Frame) : Prop := WellFounded fun v w : F.W => F.R w v ∧ w ≠ v

theorem wf_asymm {α : Type} {r : α → α → Prop} (h : WellFounded r) : ∀ a b, r a b → ¬ r b a := by
  intro a
  induction a using h.induction with
  | _ a ih => exact fun b hab hba => ih b hba a hba hab

/-- Grzegorczyk's axiom holds on Noetherian frames. -/
theorem sat_grz (hF : F.Noetherian) (a : MFml) (w e) : Sat F V w e (grz a) := by
  intro H
  suffices ∀ v, F.R w v → Sat F V v e a from this w (F.refl w)
  intro v
  induction v using hF.induction with
  | _ v ih =>
    intro hv
    refine H v hv fun u hu ha x hx => ?_
    by_cases hvx : v = x
    · subst hvx
      by_cases huv : u = v
      · exact huv ▸ ha
      · -- `u` and `v` see each other, which is impossible in a Noetherian frame.
        exact (wf_asymm hF u v ⟨hu, Ne.symm huv⟩ ⟨hx, huv⟩).elim
    · exact ih x ⟨F.trans hu hx, hvx⟩ (F.trans hv (F.trans hu hx))

theorem validOn_of_qgrz {a : IFml} (h : QGrz (T a)) (hF : F.Noetherian) : ValidOn F a :=
  fun _ hV w e => (sat_T hV a w e).1
    (sat_of_prf (fun _ ⟨b, hb⟩ => hb ▸ sat_grz hF b) h w e)

/-- Two worlds, one above the other. -/
def two : Frame where
  W := Bool
  R u v := u = true → v = true
  refl _ h := h
  trans h1 h2 h := h2 (h1 h)

theorem two_noetherian : two.Noetherian := by
  have top : Acc (fun v w : two.W => two.R w v ∧ w ≠ v) true :=
    ⟨_, fun v ⟨h, hne⟩ => absurd (h rfl).symm hne⟩
  refine ⟨fun w => ?_⟩
  cases w with
  | true => exact top
  | false =>
    refine ⟨_, fun v ⟨_, hne⟩ => ?_⟩
    cases v with
    | true => exact top
    | false => exact absurd rfl hne

/-- `QGrz` does not prove the translation of `P ∨ ¬P`. -/
theorem not_qgrz_lem : ¬ QGrz (T (.or (P 0) (.neg (P 0)))) := by
  intro h
  let V : two.Val := fun w _ _ => w = true
  have hV : Persistent two V := fun _ _ _ _ h hw => h hw
  rcases validOn_of_qgrz h two_noetherian V hV false id with h | h
  · exact Bool.noConfusion h
  · exact h true (fun _ => rfl) rfl

/-- `QGrz` is consistent. -/
theorem qgrz_consistent : ¬ QGrz .bot := fun h =>
  sat_of_prf (F := two) (V := fun _ _ _ => True) (fun _ ⟨b, hb⟩ => hb ▸ sat_grz two_noetherian b)
    h true id

/-! ## Bundles in which equal parameters may become different -/

/-- Two worlds, `false` below `true`, with two individuals each. Both individuals of the lower
world may turn into both individuals of the upper world. -/
def split : Bundle where
  W := Bool
  R u v := u = true → v = true
  refl _ h := h
  trans h1 h2 h := h2 (h1 h)
  D _ := Bool
  nonempty _ := ⟨true⟩
  ρ {u v} a b := (u = false ∧ v = true) ∨ a = b
  ρ_refl _ := .inr rfl
  ρ_trans {u v w} a b c h1 h2 := by cases u <;> cases v <;> cases w <;> simp_all
  ρ_total _ a := ⟨a, .inr rfl⟩

/-- `∃y(Px → Py)`, where `x` is the variable `0`. -/
def Drink : IFml := .ex (.imp (P 1) (P 0))

theorem qint_Drink : QInt Drink :=
  .mp (.exI (.imp (P 1) (P 0)) 0) (.mp (.mp (.s (P 0) (.imp (P 0) (P 0)) (P 0)) (.k _ _)) (.k _ _))

/-- Without the condition on equal parameters `QInt` is not sound, even if the base is
Noetherian. -/
theorem not_valid_Drink : split.NoetherianBase ∧ ¬ split.Valid False Drink := by
  refine ⟨two_noetherian, fun H => ?_⟩
  -- In the upper world `P` holds for `true` only.
  let V : split.Val := fun w _ xs => w = true ∧ xs = [true]
  have hV : split.Persistent V := by
    intro u v p xs g h huv hh ⟨hu, hxs⟩
    refine ⟨huv hu, ?_⟩
    match xs, hxs with
    | [i], hxs =>
      rcases hh.1 i with h' | h'
      · exact absurd (hu.symm.trans h'.1) Bool.noConfusion
      · exact congrArg (fun b : Bool => [b]) (h'.symm.trans (List.cons.inj hxs).1)
    | _ :: _ :: _, hxs => exact absurd (List.cons.inj hxs).2 (List.cons_ne_nil _ _)
  -- Whatever `y` is, it turns into `false` and `x` turns into `true`, even if they are equal.
  obtain ⟨d, hd⟩ := H V hV false fun _ => true
  let h : Nat → Bool := fun n => n != 0
  have := hd true (fun _ => rfl) h ⟨fun _ => .inl ⟨rfl, rfl⟩, fun h => h.elim⟩ ⟨rfl, rfl⟩
  exact Bool.false_ne_true (List.cons.inj this.2).1

end QGrzCompanion
