import QGrzCompanion.Kripke

/-!
# Kripke bundles with a Noetherian base validate `Θ` and `Θ₁`

In a Kripke bundle an individual may turn into several individuals when we move from a world
to a world above it, or even when we stay where we are. Kripke frames with expanding domains
are a special case. If the base frame has no infinite strictly ascending chain of worlds,
then the bundle validates `Θ` and `Θ₁`. Neither formula is a theorem of `QInt`, so `QInt` is
not complete with respect to these bundles.

There are two versions of the clauses for `→` and `∀`. When we move to a world above, the
parameters turn into individuals of that world. Equal parameters may be required to stay
equal or not. The parameter `E` below chooses the version: the condition is required if `E`
is true. The main results hold for both versions. The file also shows that `QInt` is sound
for the version with the condition. For the version without it, see `Sanity.lean`.
-/

namespace QGrzCompanion

universe u v

/-- An intuitionistic Kripke bundle. For `u` below `v`, the relation `ρ a b` says that the
individual `a` of `u` may turn into the individual `b` of `v`. -/
structure Bundle where
  W : Type u
  R : W → W → Prop
  refl : ∀ w, R w w
  trans : ∀ {u v w}, R u v → R v w → R u w
  D : W → Type v
  nonempty : ∀ w, Nonempty (D w)
  ρ : ∀ {u v}, D u → D v → Prop
  ρ_refl : ∀ {w} (a : D w), ρ a a
  ρ_trans : ∀ {u v w} {a : D u} {b : D v} {c : D w}, R u v → R v w → ρ a b → ρ b c → ρ a c
  ρ_total : ∀ {u v}, R u v → ∀ a : D u, ∃ b : D v, ρ a b

namespace Bundle

variable (B : Bundle.{u, v})

/-- The assignment `h` may arise from `g`: every value turns into the corresponding value,
and if `E` holds, then equal values stay equal. -/
def Inh (E : Prop) {u v : B.W} (g : Nat → B.D u) (h : Nat → B.D v) : Prop :=
  (∀ i, B.ρ (g i) (h i)) ∧ (E → ∀ i j, g i = g j → h i = h j)

/-- A valuation says for every world which atoms hold for its individuals. -/
abbrev Val := ∀ w : B.W, Nat → List (B.D w) → Prop

/-- Atoms stay true when we move up. Here equal individuals always stay equal. -/
def Persistent (V : B.Val) : Prop :=
  ∀ (u v : B.W) (p : Nat) (xs : List Nat) (g : Nat → B.D u) (h : Nat → B.D v),
    B.R u v → B.Inh True g h →
    V u p (xs.map g) → V v p (xs.map h)

/-- Forcing in the model given by the bundle and a valuation. -/
def Forces (E : Prop) (V : B.Val) : (w : B.W) → (Nat → B.D w) → IFml → Prop
  | w, g, .atom p xs => V w p (xs.map g)
  | _, _, .bot => False
  | w, g, .and a b => Forces E V w g a ∧ Forces E V w g b
  | w, g, .or a b => Forces E V w g a ∨ Forces E V w g b
  | w, g, .imp a b => ∀ v, B.R w v → ∀ h, B.Inh E g h → Forces E V v h a → Forces E V v h b
  | w, g, .all a => ∀ v, B.R w v → ∀ h, B.Inh E g h → ∀ d, Forces E V v (cons d h) a
  | w, g, .ex a => ∃ d, Forces E V w (cons d g) a

/-- The formula `a` is valid in the bundle. -/
def Valid (E : Prop) (a : IFml) : Prop :=
  ∀ V, B.Persistent V → ∀ w g, B.Forces E V w g a

/-- There is no infinite strictly ascending chain of worlds. -/
def NoetherianBase : Prop := WellFounded fun v w : B.W => B.R w v ∧ w ≠ v

variable {B} {V : B.Val} {E : Prop}

theorem inh_refl {w : B.W} (g : Nat → B.D w) : B.Inh E g g :=
  ⟨fun i => B.ρ_refl (g i), fun _ _ _ h => h⟩

/-- An assignment can be followed to every world above, with a prescribed value for one
variable. -/
theorem follow {u v : B.W} (huv : B.R u v) (g : Nat → B.D u) (i : Nat) (b : B.D v)
    (hb : B.ρ (g i) b) : ∃ h : Nat → B.D v, B.Inh E g h ∧ h i = b := by
  classical
  let f : B.D u → B.D v := fun a => if a = g i then b else (B.ρ_total huv a).choose
  refine ⟨fun n => f (g n), ⟨fun n => ?_, fun _ _ _ h => congrArg f h⟩, by simp [f]⟩
  by_cases h : g n = g i
  · simpa [f, h] using hb
  · simpa [f, h] using (B.ρ_total huv (g n)).choose_spec

theorem follow' {u v : B.W} (huv : B.R u v) (g : Nat → B.D u) :
    ∃ h : Nat → B.D v, B.Inh E g h :=
  have ⟨b, hb⟩ := B.ρ_total huv (g 0)
  have ⟨h, hh, _⟩ := follow huv g 0 b hb
  ⟨h, hh⟩

/-- In a bundle with Noetherian base no property of worlds can change for ever. -/
theorem no_alternation (hB : B.NoetherianBase) (C A : B.W → Prop)
    (h1 : ∀ w, C w → ∃ v, B.R w v ∧ C v ∧ A v) (h2 : ∀ w, C w → ∃ v, B.R w v ∧ C v ∧ ¬ A v) :
    ∀ w, ¬ C w := by
  intro w
  induction w using hB.induction with
  | _ w ih =>
    intro hw
    by_cases hA : A w
    · obtain ⟨v, hv, hC, hn⟩ := h2 w hw
      exact ih v ⟨hv, fun e => hn (e ▸ hA)⟩ hC
    · obtain ⟨v, hv, hC, hn⟩ := h1 w hw
      exact ih v ⟨hv, fun e => hA (e ▸ hn)⟩ hC

/-- **`Θ` is valid in every Kripke bundle with a Noetherian base.** -/
theorem valid_Theta (hB : B.NoetherianBase) : B.Valid E Theta := by
  intro V _ w₀ g₀ w hw g _ ⟨H1, H2⟩
  -- `A` says that some individual has `P` but not `Q`. It would change for ever above `w`.
  refine no_alternation hB (C := fun v => B.R w v)
    (A := fun v => ∃ d, V v 0 [d] ∧ ¬ V v 1 [d]) ?_ ?_ w (B.refl w)
  · intro v hv
    obtain ⟨h, hh⟩ := follow' hv g
    refine Classical.byContradiction fun no => H1 v hv h hh ?_
    intro u hu k _ d z hz l _ hP
    exact Classical.byContradiction fun hQ =>
      no ⟨z, B.trans hu hz, B.trans hv (B.trans hu hz), l 0, hP, hQ⟩
  · intro v hv
    obtain ⟨h, hh⟩ := follow' hv g
    refine Classical.byContradiction fun no => H2 v hv h hh ?_
    intro u hu k _ c z hz l _ hD
    refine Classical.byContradiction fun hP =>
      no ⟨z, B.trans hu hz, B.trans hv (B.trans hu hz), fun ⟨d, hd, hnd⟩ => ?_⟩
    rcases hD z (B.refl z) l (inh_refl l) d z (B.refl z) _ (inh_refl _) hd with h | h
    · exact hnd h
    · exact hP h

/-! ## The formula `Θ₁` -/

/-- `¬¬P` holds for the individual `d` of the world `w`. -/
def NN (V : B.Val) {w : B.W} (d : B.D w) : Prop :=
  ∀ v, B.R w v → ∀ b : B.D v, B.ρ d b → ¬ ∀ u, B.R v u → ∀ c : B.D u, B.ρ b c → ¬ V u 0 [c]

/-- `Γ = ∀x(¬¬Px → Px)` holds at the world `w`. -/
def Gam (V : B.Val) (w : B.W) : Prop :=
  ∀ v, B.R w v → ∀ d : B.D v, NN V d → V v 0 [d]

theorem forces_NNP {w : B.W} (g : Nat → B.D w) (i : Nat) :
    B.Forces E V w g (NNP i) ↔ NN V (g i) := by
  constructor
  · intro H v hv b hb no
    obtain ⟨h, hh, rfl⟩ := follow hv g i b hb
    exact H v hv h hh fun u hu k hk hP => no u hu (k i) (hk.1 i) hP
  · intro H v hv h hh no
    refine H v hv (h i) (hh.1 i) fun u hu c hc hP => ?_
    obtain ⟨k, hk, rfl⟩ := follow hu h i c hc
    exact no u hu k hk hP

theorem forces_Gamma {w : B.W} (g : Nat → B.D w) : B.Forces E V w g Gamma ↔ Gam V w := by
  constructor
  · intro H v hv d hd
    obtain ⟨h, hh⟩ := follow' hv g
    exact H v hv h hh d v (B.refl v) _ (inh_refl _) ((forces_NNP _ 0).2 hd)
  · intro H v hv h _ d u hu k _ hk
    exact H u (B.trans hv hu) (k 0) ((forces_NNP _ 0).1 hk)

/-- **`Θ₁` is valid in every Kripke bundle with a Noetherian base.** -/
theorem valid_Theta1 (hB : B.NoetherianBase) : B.Valid E Theta1 := by
  intro V _ w₀ g₀ w hw g _ H
  rw [forces_Gamma]
  refine Classical.byContradiction fun no => ?_
  -- `A₁` says that some individual has `¬¬P` but not `P`. It would change for ever in the
  -- worlds above `w` where `Γ` fails.
  refine no_alternation hB (C := fun v => B.R w v ∧ ¬ Gam V v)
    (A := fun v => ∃ d : B.D v, NN V d ∧ ¬ V v 0 [d]) ?_ ?_ w ⟨B.refl w, no⟩
  · intro v ⟨hv, hG⟩
    refine Classical.byContradiction fun no => hG fun u hu d hd => ?_
    refine Classical.byContradiction fun hP => no ⟨u, hu, ⟨B.trans hv hu, fun hG' => ?_⟩, d, hd, hP⟩
    exact hP (hG' u (B.refl u) d hd)
  · intro v ⟨hv, hG⟩
    obtain ⟨h, hh⟩ := follow' hv g
    refine Classical.byContradiction fun no => hG ((forces_Gamma h).1 (H v hv h hh ?_))
    intro u hu k _ c z hz l _ hD
    refine Classical.byContradiction fun hor => ?_
    have hc : ¬ NN V (l 0) := fun h => hor (.inl ((forces_NNP l 0).2 h))
    have hG' : ¬ Gam V z := fun h => hor (.inr ((forces_Gamma l).2 h))
    refine no ⟨z, B.trans hu hz, ⟨B.trans hv (B.trans hu hz), hG'⟩, fun ⟨d, hd, hnd⟩ => ?_⟩
    rcases hD z (B.refl z) l (inh_refl l) d z (B.refl z) _ (inh_refl _)
      ((forces_NNP _ 0).2 hd) with h | h
    · exact hnd h
    · exact hc ((forces_NNP _ 1).1 h)

/-! ## Soundness

`QInt` is sound for all bundles if equal parameters stay equal. This is not needed for the
main results. It is a check of the definitions. -/

theorem inh_trans {u v w : B.W} (huv : B.R u v) (hvw : B.R v w) {g : Nat → B.D u}
    {h : Nat → B.D v} {k : Nat → B.D w} (h1 : B.Inh E g h) (h2 : B.Inh E h k) : B.Inh E g k :=
  ⟨fun i => B.ρ_trans huv hvw (h1.1 i) (h2.1 i), fun e i j x => h2.2 e i j (h1.2 e i j x)⟩

/-- Given a renaming `f`, every assignment that arises from `g ∘ f` is `h ∘ f` for some `h`
that arises from `g`. -/
theorem extend {u v : B.W} (huv : B.R u v) (f : Nat → Nat) (g : Nat → B.D u) (k : Nat → B.D v)
    (hk : B.Inh True (fun n => g (f n)) k) :
    ∃ h : Nat → B.D v, B.Inh True g h ∧ (fun n => h (f n)) = k := by
  classical
  let F : B.D u → B.D v := fun a =>
    if H : ∃ m, g (f m) = a then k H.choose else (B.ρ_total huv a).choose
  have hF : ∀ m, F (g (f m)) = k m := fun m => by
    have H : ∃ m', g (f m') = g (f m) := ⟨m, rfl⟩
    simp only [F, dite_eq_left H]
    exact hk.2 trivial _ _ H.choose_spec
  refine ⟨fun n => F (g n), ⟨fun n => ?_, fun _ _ _ h => congrArg F h⟩, funext hF⟩
  by_cases H : ∃ m, g (f m) = g n
  · obtain ⟨m, hm⟩ := H
    show B.ρ (g n) (F (g n))
    rw [← hm, hF]
    exact hk.1 m
  · simp only [F, dite_eq_right H]
    exact (B.ρ_total huv (g n)).choose_spec

theorem forces_ren : ∀ (a : IFml) (f : Nat → Nat) (w : B.W) (g : Nat → B.D w),
    B.Forces True V w g (a.ren f) ↔ B.Forces True V w (fun n => g (f n)) a
  | .atom p xs, f, w, g => by simp only [IFml.ren, Forces, List.map_map]; exact Iff.rfl
  | .bot, _, _, _ => Iff.rfl
  | .and a b, f, w, g => and_congr (forces_ren a f w g) (forces_ren b f w g)
  | .or a b, f, w, g => or_congr (forces_ren a f w g) (forces_ren b f w g)
  | .imp a b, f, w, g => by
      constructor
      · intro H v hv k hk ha
        obtain ⟨h, hh, rfl⟩ := extend hv f g k hk
        exact (forces_ren b f v h).1 (H v hv h hh ((forces_ren a f v h).2 ha))
      · intro H v hv h hh ha
        exact (forces_ren b f v h).2 (H v hv _ ⟨fun i => hh.1 (f i), fun e i j => hh.2 e _ _⟩
          ((forces_ren a f v h).1 ha))
  | .all a, f, w, g => by
      constructor
      · intro H v hv k hk d
        obtain ⟨h, hh, rfl⟩ := extend hv f g k hk
        have := (forces_ren a (up f) v (cons d h)).1 (H v hv h hh d)
        rwa [cons_up] at this
      · intro H v hv h hh d
        refine (forces_ren a (up f) v (cons d h)).2 ?_
        rw [cons_up]
        exact H v hv _ ⟨fun i => hh.1 (f i), fun e i j => hh.2 e _ _⟩ d
  | .ex a, f, w, g => by
      refine exists_congr fun d => ?_
      have := forces_ren a (up f) w (cons d g)
      rwa [cons_up] at this

/-- Forced formulas stay forced when we move up. -/
theorem Forces.mono (hV : B.Persistent V) :
    ∀ (a : IFml) {w v : B.W} {g : Nat → B.D w} {h : Nat → B.D v}, B.R w v → B.Inh True g h →
      B.Forces True V w g a → B.Forces True V v h a
  | .atom _ _, _, _, _, _, hv, hh, H => hV _ _ _ _ _ _ hv hh H
  | .bot, _, _, _, _, _, _, H => H
  | .and a b, _, _, _, _, hv, hh, H => ⟨mono hV a hv hh H.1, mono hV b hv hh H.2⟩
  | .or a b, _, _, _, _, hv, hh, H => H.imp (mono hV a hv hh) (mono hV b hv hh)
  | .imp _ _, _, _, _, _, hv, hh, H =>
      fun u hu k hk => H u (B.trans hv hu) k (inh_trans hv hu hh hk)
  | .all _, _, _, _, _, hv, hh, H =>
      fun u hu k hk => H u (B.trans hv hu) k (inh_trans hv hu hh hk)
  | .ex a, _, _, g, h, hv, hh, ⟨d, H⟩ => by
      -- The witness `d` is followed in the same way as an equal parameter.
      obtain ⟨k, hk, e⟩ := extend hv Nat.succ (cons d g) h hh
      refine ⟨k 0, ?_⟩
      have : cons (k 0) h = k := by
        funext n
        cases n with
        | zero => rfl
        | succ n => exact (congrFun e n).symm
      rw [this]
      exact mono hV a hv hk H

/-- **Soundness.** Every theorem of `QInt` is valid in every bundle. -/
theorem valid_of_qint {a : IFml} (h : QInt a) (B : Bundle.{u, v}) : B.Valid True a := by
  intro V hV
  induction h with
  | extra h => exact h.elim
  | k a b => exact fun w g v _ h _ ha u hu k hk _ => ha.mono hV a hu hk
  | s a b c =>
    exact fun w g v _ h _ h1 u hu k hk h2 x hx l hl ha =>
      h1 x (B.trans hu hx) l (inh_trans hu hx hk hl) ha x (B.refl x) l (inh_refl l)
        (h2 x hx l hl ha)
  | andI a b => exact fun w g v _ h _ ha u hu k hk hb => ⟨ha.mono hV a hu hk, hb⟩
  | andL a b => exact fun w g v _ h _ H => H.1
  | andR a b => exact fun w g v _ h _ H => H.2
  | orL a b => exact fun w g v _ h _ H => .inl H
  | orR a b => exact fun w g v _ h _ H => .inr H
  | orE a b c =>
    exact fun w g v _ h _ h1 u hu k hk h2 x hx l hl H =>
      H.elim (h1 x (B.trans hu hx) l (inh_trans hu hx hk hl)) (h2 x hx l hl)
  | botE a => exact fun w g v _ h _ H => H.elim
  | allE a t =>
    intro w g v _ h _ H
    rw [forces_ren, cons_inst]
    exact H v (B.refl v) h (inh_refl h) (h t)
  | allD a b =>
    intro w g v _ h _ H u hu k hk hb x hx l hl d
    exact H x (B.trans hu hx) l (inh_trans hu hx hk hl) d x (B.refl x) _ (inh_refl _)
      ((forces_ren b Nat.succ x _).2 (hb.mono hV b hx hl))
  | exI a t =>
    intro w g v _ h _ H
    rw [forces_ren, cons_inst] at H
    exact ⟨h t, H⟩
  | exD a b =>
    intro w g v _ h _ H u hu k hk ⟨d, ha⟩
    exact (forces_ren b Nat.succ u _).1 (H u hu k hk d u (B.refl u) _ (inh_refl _) ha)
  | mp _ _ ih1 ih2 => exact fun w g => ih1 w g w (B.refl w) g (inh_refl g) (ih2 w g)
  | gen _ ih => exact fun w g v _ h _ d => ih v _

end Bundle

end QGrzCompanion
