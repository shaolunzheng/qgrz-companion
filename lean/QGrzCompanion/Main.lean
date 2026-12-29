import QGrzCompanion.Kripke
import QGrzCompanion.Derivation
import QGrzCompanion.Embedding
import QGrzCompanion.Bundles

/-!
# The main results

`QGrz` is not a modal companion of `QInt`: the Gödel translation `T` maps theorems of `QInt`
to theorems of `QGrz`, but it is not faithful. Two formulas show this,

* `Θ = ¬(¬∀x(Px → Qx) ∧ ¬∀y(∀x(Px → Qx ∨ Py) → Py))`, with two unary predicate letters, and
* `Θ₁ = (∀y(∀x(¬¬Px → Px ∨ ¬¬Py) → ¬¬Py ∨ Γ) → Γ) → Γ`, where `Γ = ∀x(¬¬Px → Px)`, with one.
-/

namespace QGrzCompanion

universe u v

/-- `QInt` does not prove `Θ`. -/
theorem not_qint_Theta : ¬ QInt Theta := fun h => not_validOn_chain (qint_validOn h chain)

/-- `QLC.CD` does not prove `Θ` either. -/
theorem not_qlccd_Theta : ¬ QLCCD Theta := fun h => not_validOn_chain (qlccd_validOn_chain h)

/-- `QInt` does not prove `Θ₁`. -/
theorem not_qint_Theta1 : ¬ QInt Theta1 := fun h => not_validOn_comb (qint_validOn h comb)

/-- `QGrz` proves the translation of `Θ`. -/
theorem qgrz_T_Theta : QGrz (T Theta) := T_Theta_of_one_instance ⟨_, rfl⟩

/-- `QGrz` proves the translation of `Θ₁`. -/
theorem qgrz_T_Theta1 : QGrz (T Theta1) := T_Theta1_of_one_instance ⟨_, rfl⟩

/-- **Theorem 1.** `T` maps `QInt` into `QGrz`, but `QGrz` proves `T Θ` and `QInt` does not
prove `Θ`. -/
theorem theorem1 : (∀ a, QInt a → QGrz (T a)) ∧ QGrz (T Theta) ∧ ¬ QInt Theta :=
  ⟨fun _ => qgrz_of_qint, qgrz_T_Theta, not_qint_Theta⟩

/-- **Theorem 2.** The same holds for `Θ₁`, which has a single unary predicate letter. -/
theorem theorem2 : QGrz (T Theta1) ∧ ¬ QInt Theta1 := ⟨qgrz_T_Theta1, not_qint_Theta1⟩

/-- **`QGrz` is not a modal companion of `QInt`**, and neither is any logic that contains
`QGrz`. -/
theorem not_modal_companion (M : MFml → Prop) (hM : ∀ a, QGrz a → M a) :
    ¬ IsModalCompanion M QInt :=
  fun h => not_qint_Theta ((h Theta).2 (hM _ qgrz_T_Theta))

/-- More generally, let `L` be a set of formulas that are valid on the frame `(Nat, ≤)` with
constant domain `Nat`. Then no logic that contains `QGrz` is a modal companion of `L`. -/
theorem no_companion_of_chain (L : IFml → Prop) (hL : ∀ a, L a → ValidOn chain a)
    (M : MFml → Prop) (hM : ∀ a, QGrz a → M a) : ¬ IsModalCompanion M L :=
  fun h => not_validOn_chain (hL _ ((h Theta).2 (hM _ qgrz_T_Theta)))

/-- **Corollary 3.** This applies to all logics between `QInt` and `QLC.CD`. -/
theorem corollary3 (L : IFml → Prop) (hL : ∀ a, L a → QLCCD a)
    (M : MFml → Prop) (hM : ∀ a, QGrz a → M a) : ¬ IsModalCompanion M L :=
  no_companion_of_chain L (fun a h => qlccd_validOn_chain (hL a h)) M hM

/-- **Theorem 4.** `Θ` and `Θ₁` are valid in all Kripke bundles with a Noetherian base. This
holds for both versions of the forcing clauses: `E` says whether equal parameters have to stay
equal when we move up. -/
theorem theorem4 (B : Bundle.{u, v}) (hB : B.NoetherianBase) (E : Prop) :
    B.Valid E Theta ∧ B.Valid E Theta1 :=
  ⟨Bundle.valid_Theta hB, Bundle.valid_Theta1 hB⟩

/-- So `QInt` is not complete with respect to Kripke bundles with a Noetherian base. -/
theorem qint_incomplete (E : Prop) :
    ¬ ∀ a, QInt a ↔ ∀ B : Bundle.{u, v}, B.NoetherianBase → B.Valid E a :=
  fun h => not_qint_Theta1 ((h Theta1).2 fun _ hB => Bundle.valid_Theta1 hB)

end QGrzCompanion
