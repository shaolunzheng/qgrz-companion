import QGrzCompanion.TreeMap
import QGrzCompanion.TreeModel
import QGrzCompanion.Canonical

/-!
# `S4` is the only propositional logic that works

Let `Λ` be a set of propositional modal formulas, and let `QExt Λ` be the predicate logic that
arises from `QS4` by adding all substitution instances of formulas of `Λ`. This logic is a
modal companion of `QInt` if and only if `S4` proves all formulas of `Λ`.
-/

namespace QGrzCompanion

/-- The predicate logic of a set of propositional formulas, above `QS4`. -/
def QExt (L : PFml → Prop) : MFml → Prop := MPrf fun b => ∃ a, L a ∧ ∃ f, b = a.subst f

/-- The axioms of constant domains. -/
inductive CDAx : IFml → Prop
  | cd (a b) : CDAx (.imp (.all (.or a (b.ren Nat.succ))) (.or (.all a) b))

/-- `QInt.CD`: intuitionistic predicate logic with constant domains. -/
def QIntCD : IFml → Prop := IPrf CDAx

/-- More axioms prove more theorems. -/
theorem IPrf.mono {Ax Ax' : IFml → Prop} (hAx : ∀ a, Ax a → Ax' a) {a} (h : IPrf Ax a) :
    IPrf Ax' a := by
  induction h with
  | extra h => exact .extra (hAx _ h)
  | k a b => exact .k a b
  | s a b c => exact .s a b c
  | andI a b => exact .andI a b
  | andL a b => exact .andL a b
  | andR a b => exact .andR a b
  | orL a b => exact .orL a b
  | orR a b => exact .orR a b
  | orE a b c => exact .orE a b c
  | botE a => exact .botE a
  | allE a t => exact .allE a t
  | allD a b => exact .allD a b
  | exI a t => exact .exI a t
  | exD a b => exact .exD a b
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | gen _ ih => exact .gen ih

/-- `QInt.CD` is sound for constant domains. -/
theorem qintcd_validOn {a : IFml} (h : QIntCD a) (F : Frame) : ValidOn F a := by
  refine soundness ?_ h
  intro _ h V hV w e
  cases h with
  | cd a b =>
    intro v _ H
    by_cases hb : Forces F V v e b
    · exact .inr hb
    · refine .inl fun u hu d => ?_
      rcases H v (F.refl v) d with h | h
      · exact h.mono hV a hu
      · exact absurd ((forces_ren b Nat.succ v _).1 h) hb

/-- **The main step.** Let `a` be a propositional formula that `S4` does not prove. Then there is an
intuitionistic sentence `c` that `QInt.CD` does not prove, although every logic above `QS4`
that proves all instances of `a` proves `T c`. -/
theorem exists_separating {a : PFml} (h : ¬ S4 a) : ∃ c : IFml, ¬ QIntCD c ∧
    ∀ Ax : MFml → Prop, (∀ f, MPrf Ax (a.subst f)) → MPrf Ax (T c) := by
  obtain ⟨m, v, k, j, hj, h⟩ := exists_countertree h
  exact ⟨Forest.treeFml m v k, fun hc => Forest.not_validOn_tree m v k (qintcd_validOn hc _),
    fun _ hAx => T_treeFml_of_instances hAx h⟩

/-- Let `L` be a logic between `QInt` and `QInt.CD`. If a logic above `QS4` is a modal companion
of `L`, then all propositional formulas that it proves with all their instances are theorems
of `S4`. -/
theorem propositional_part {L : IFml → Prop} (hL : ∀ a, L a → QIntCD a) {Ax : MFml → Prop}
    (h : IsModalCompanion (MPrf Ax) L) {a : PFml} (ha : ∀ f, MPrf Ax (a.subst f)) : S4 a :=
  Classical.byContradiction fun hn => by
    obtain ⟨c, hc, h'⟩ := exists_separating hn
    exact hc (hL c ((h c).2 (h' Ax ha)))

/-- Instances of theorems of `S4` are theorems of `QS4`. -/
theorem qs4_subst {a : PFml} (h : S4 a) (f : Nat → MFml) : QS4 (a.subst f) := by
  induction h with
  | k a b => exact .k _ _
  | s a b c => exact .s _ _ _
  | andI a b => exact .andI _ _
  | andL a b => exact .andL _ _
  | andR a b => exact .andR _ _
  | orL a b => exact .orL _ _
  | orR a b => exact .orR _ _
  | orE a b c => exact .orE _ _ _
  | dne a => exact .dne _
  | boxK a b => exact .boxK _ _
  | boxT a => exact .boxT _
  | box4 a => exact .box4 _
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | nec _ ih => exact .nec ih

/-- **`S4` is the only propositional logic whose predicate version is a modal companion of
`QInt`.** -/
theorem companion_iff (L : PFml → Prop) : IsModalCompanion (QExt L) QInt ↔ ∀ a, L a → S4 a := by
  constructor
  · intro h a ha
    exact propositional_part (fun a h => h.mono (fun _ h => h.elim)) h
      fun f => .extra ⟨a, ha, f, rfl⟩
  · intro h a
    refine ⟨fun ha => (qs4_of_qint ha).mono fun _ h => h.elim, fun ha => (qs4_companion a).2 ?_⟩
    -- All axioms of `QExt L` are theorems of `QS4`.
    have : ∀ {b}, QExt L b → QS4 b := fun hb => by
      induction hb with
      | extra h' => obtain ⟨a, ha, f, rfl⟩ := h'; exact qs4_subst (h a ha) f
      | k a b => exact .k a b
      | s a b c => exact .s a b c
      | andI a b => exact .andI a b
      | andL a b => exact .andL a b
      | andR a b => exact .andR a b
      | orL a b => exact .orL a b
      | orR a b => exact .orR a b
      | orE a b c => exact .orE a b c
      | dne a => exact .dne a
      | allE a t => exact .allE a t
      | allD a b => exact .allD a b
      | exI a t => exact .exI a t
      | exD a b => exact .exD a b
      | boxK a b => exact .boxK a b
      | boxT a => exact .boxT a
      | box4 a => exact .box4 a
      | mp _ _ ih1 ih2 => exact .mp ih1 ih2
      | gen _ ih => exact .gen ih
      | nec _ ih => exact .nec ih
    exact this ha

end QGrzCompanion
