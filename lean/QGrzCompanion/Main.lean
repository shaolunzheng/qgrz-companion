import QGrzCompanion.Kripke
import QGrzCompanion.Derivation
import QGrzCompanion.Embedding
import QGrzCompanion.Bundles
import QGrzCompanion.Only
import QGrzCompanion.Chain
import QGrzCompanion.Arithmetic
import QGrzCompanion.NoOr
import QGrzCompanion.Sanity
import QGrzCompanion.Monadic

/-!
# The main results

`QGrz` is not a modal companion of `QInt`: the Gödel translation `T` maps theorems of `QInt`
to theorems of `QGrz`, but it is not faithful. Two formulas show this,

* `Θ = ¬(¬∀x(Px → Qx) ∧ ¬∀y(∀x(Px → Qx ∨ Py) → Py))`, with two unary predicate letters, and
* `Θ₁ = (∀y(∀x(¬¬Px → Px ∨ ¬¬Py) → ¬¬Py ∨ Γ) → Γ) → Γ`, where `Γ = ∀x(¬¬Px → Px)`, with one.

Further results are in other files:

* Theorem 5, `companion_iff` in `Only.lean`: `S4` is the only propositional modal logic whose
  predicate version is a modal companion of `QInt`.
* Theorem 6, `qlkur_companion` in `Canonical.lean`: the logic `QLKur` is a modal companion of
  `QInt`.
* Theorem 7, in `Chain.lean`: `QLKur` belongs to an infinite, strictly ascending chain of modal
  companions of `QInt`.
* Theorem 8, `Monadic.theorem8` in `Monadic.lean`: for formulas with one variable, `MGrz` is
  not a maximal modal companion.
* Theorem 9, `Monadic.theorem9` in `Many.lean`: for formulas with one variable, there are
  infinitely many maximal modal companions.
* Theorem 10, `true_iff_companion` and `fl_enc_iff` in `Arithmetic.lean`: `QInt` has no greatest
  modal companion. The last step, an application of Tarski's theorem, is not formalized.
* Theorem 12, `NoOr.no_or` in `NoOr.lean`: for formulas without disjunction the translation
  into `QGrz` is faithful.

Theorem 11 of the paper is not formalized.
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
constant domain `Nat`. If `M` proves `T Θ`, then `M` is not a modal companion of `L`. -/
theorem no_companion_of_chain (L : IFml → Prop) (hL : ∀ a, L a → ValidOn chain a)
    (M : MFml → Prop) (hM : M (T Theta)) : ¬ IsModalCompanion M L :=
  fun h => not_validOn_chain (hL _ ((h Theta).2 hM))

/-- **Corollary 3.** No logic between `QInt` and `QLC.CD` has a modal companion that contains
`QS4.1`. -/
theorem corollary3 (L : IFml → Prop) (hL : ∀ a, L a → QLCCD a)
    (M : MFml → Prop) (hM : ∀ a, QS41 a → M a) : ¬ IsModalCompanion M L :=
  no_companion_of_chain L (fun a h => qlccd_validOn_chain (hL a h)) M
    (hM _ (T_Theta_of_mck ⟨_, rfl⟩))

/-- The same holds for `QGrz` in place of `QS4.1`. -/
theorem corollary3_qgrz (L : IFml → Prop) (hL : ∀ a, L a → QLCCD a)
    (M : MFml → Prop) (hM : ∀ a, QGrz a → M a) : ¬ IsModalCompanion M L :=
  no_companion_of_chain L (fun a h => qlccd_validOn_chain (hL a h)) M (hM _ qgrz_T_Theta)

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

/-- **Theorem 5.** `S4` is the only propositional modal logic whose predicate version is a modal
companion of `QInt`. -/
theorem theorem5 (L : PFml → Prop) : IsModalCompanion (QExt L) QInt ↔ ∀ a, L a → S4 a :=
  companion_iff L

/-- **Theorem 6.** `QLKur` is a modal companion of `QInt`, and it is stronger than `QS4`. -/
theorem theorem6 : IsModalCompanion QLKur QInt ∧ ∃ a, QLKur a ∧ ¬ QS4 a :=
  ⟨qlkur_companion, _, .extra ⟨.atom 0 [0], rfl⟩, not_qs4_lkur⟩

/-- **Theorem 7.** The logics `QLKurN n` are modal companions of `QInt`. Each of them is a proper
sublogic of the next one. -/
theorem theorem7 (n : Nat) : IsModalCompanion (QLKurN n) QInt ∧
    (∀ a, QLKurN n a → QLKurN (n + 1) a) ∧ ∃ a, QLKurN (n + 1) a ∧ ¬ QLKurN n a :=
  ⟨qlkurN_companion n, fun _ h => h.mono fun _ ⟨k, b, hk, e⟩ => ⟨k, b, Nat.le_succ_of_le hk, e⟩,
    _, .extra ⟨n + 1, _, Nat.le_refl _, rfl⟩, not_qlkurN_succ n⟩

/-- The logic `QLKur` is contained in `QLKurN 1`. So it is not a maximal modal companion. -/
theorem qlkurN_one {a : MFml} (h : QLKur a) : QLKurN 1 a :=
  h.mono fun _ ⟨b, e⟩ => ⟨1, b, Nat.le_refl 1, e⟩

/-- **Theorem 10, the formalized part.** Suppose that `QInt` has a greatest modal companion. Then a
sentence of arithmetic is true if and only if `QS4` with the axiom `enc a` is a modal companion of
`QInt`. The second condition can be expressed in arithmetic, since the theorems of `QInt` and of
`Gen a.enc` are given by calculi. This contradicts Tarski's theorem. -/
theorem theorem10 {G : MFml → Prop} (hG : Greatest G) {a : AFml} (ha : a.Sentence) :
    a.True ↔ IsModalCompanion (Gen a.enc) QInt := true_iff_companion hG ha

/-- **Theorem 12.** For formulas without disjunction the translation into `QGrz` is faithful. -/
theorem theorem12 {a : IFml} (ha : NoOr.OrFree a) : QGrz (T a) ↔ QInt a := NoOr.no_or ha

end QGrzCompanion
