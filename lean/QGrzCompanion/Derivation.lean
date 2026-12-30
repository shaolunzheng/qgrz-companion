import QGrzCompanion.Syntax

/-!
# `QGrz` proves the translations of `Θ` and `Θ₁`

Both derivations use the switching lemma, and through it a single instance of Grzegorczyk's
axiom, for a sentence. All other steps are in `QS4`.
-/

namespace QGrzCompanion

/-! ## Derivations from hypotheses -/

/-- `Der Ax G a`: the formula `a` follows from the list `G` of hypotheses. Only modus ponens
may be applied to formulas that depend on hypotheses. -/
inductive Der (Ax : MFml → Prop) (G : List MFml) : MFml → Prop
  | hyp {a} : a ∈ G → Der Ax G a
  | thm {a} : MPrf Ax a → Der Ax G a
  | mp {a b} : Der Ax G (.imp a b) → Der Ax G a → Der Ax G b

/-- All formulas of the list are boxed. -/
class Boxed (G : List MFml) : Prop where
  out : ∀ x, x ∈ G → ∃ y, x = .box y

instance : Boxed [] := ⟨fun _ h => nomatch h⟩

instance {a : MFml} {G : List MFml} [h : Boxed G] : Boxed (.box a :: G) :=
  ⟨fun x hx => by
    cases hx with
    | head => exact ⟨a, rfl⟩
    | tail _ hx => exact h.out x hx⟩

instance {G : List MFml} [h : Boxed G] : Boxed (G.map MFml.sh) :=
  ⟨fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨z, rfl⟩ := h.out y hy
    exact ⟨z.ren Nat.succ, rfl⟩⟩

namespace Der

variable {Ax : MFml → Prop} {G : List MFml} {a b c : MFml}

/-- The deduction theorem. -/
theorem intro (h : Der Ax (a :: G) b) : Der Ax G (.imp a b) := by
  induction h with
  | hyp h =>
    cases h with
    | head => exact .mp (.mp (.thm (.s a (.imp a a) a)) (.thm (.k a (.imp a a)))) (.thm (.k a a))
    | tail _ h => exact .mp (.thm (.k _ a)) (.hyp h)
  | thm h => exact .mp (.thm (.k _ a)) (.thm h)
  | mp _ _ ih1 ih2 => exact .mp (.mp (.thm (.s a _ _)) ih1) ih2

theorem closed (h : Der Ax [] a) : MPrf Ax a := by
  induction h with
  | hyp h => cases h
  | thm h => exact h
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2

theorem weak {G' : List MFml} (hs : ∀ x, x ∈ G → x ∈ G') (h : Der Ax G a) : Der Ax G' a := by
  induction h with
  | hyp h => exact .hyp (hs _ h)
  | thm h => exact .thm h
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2

/-- Discharge a derivation from one more hypothesis, in a possibly larger context. -/
theorem cut {G' : List MFml} (h : Der Ax (a :: G) b) (ha : Der Ax G' a)
    (hs : ∀ x, x ∈ G → x ∈ G') : Der Ax G' b :=
  .mp (h.intro.weak hs) ha

/-- Necessitation, if all hypotheses are boxed. -/
theorem nec [hG : Boxed G] (h : Der Ax G a) : Der Ax G (.box a) := by
  induction h with
  | hyp h => obtain ⟨y, rfl⟩ := hG.out _ h; exact .mp (.thm (.box4 y)) (.hyp h)
  | thm h => exact .thm (.nec h)
  | mp _ _ ih1 ih2 => exact .mp (.mp (.thm (.boxK _ _)) ih1) ih2

theorem unbox (h : Der Ax G (.box a)) : Der Ax G a := .mp (.thm (.boxT a)) h

/-- Generalization. The shifted hypotheses do not contain the generalized variable. -/
theorem gen : ∀ {G : List MFml} {a}, Der Ax (G.map MFml.sh) a → Der Ax G (.all a)
  | [], _, h => .thm (.gen h.closed)
  | g :: G, a, h => by
      have h1 : Der Ax G (.all (.imp g.sh a)) := gen (G := G) (Der.intro h)
      have h2 : Der Ax G (.imp g (.all a)) := .mp (.thm (.allD a g)) h1
      exact .mp (h2.weak fun x hx => .tail _ hx) (.hyp (.head _))

/-- `□∀□` introduction, the form in which `T` translates `∀x(a → b)`. -/
theorem boxAll [Boxed G] (h : Der Ax (a :: G.map MFml.sh) b) :
    Der Ax G (.box (.all (.box (.imp a b)))) :=
  .nec (.gen (.nec h.intro))

theorem allE (t : Nat) (h : Der Ax G (.all a)) : Der Ax G (a.ren (inst t)) :=
  .mp (.thm (.allE a t)) h

theorem exE (h : Der Ax G (.ex a)) (h' : Der Ax (a :: G.map MFml.sh) b.sh) : Der Ax G b :=
  .mp (.mp (.thm (.exD a b)) (gen (Der.intro h'))) h

theorem andI (h1 : Der Ax G a) (h2 : Der Ax G b) : Der Ax G (.and a b) :=
  .mp (.mp (.thm (.andI a b)) h1) h2

theorem andL (h : Der Ax G (.and a b)) : Der Ax G a := .mp (.thm (.andL a b)) h

theorem andR (h : Der Ax G (.and a b)) : Der Ax G b := .mp (.thm (.andR a b)) h

theorem orL (h : Der Ax G a) : Der Ax G (.or a b) := .mp (.thm (.orL a b)) h

theorem orR (h : Der Ax G b) : Der Ax G (.or a b) := .mp (.thm (.orR a b)) h

theorem orE (h : Der Ax G (.or a b)) (h1 : Der Ax (a :: G) c) (h2 : Der Ax (b :: G) c) :
    Der Ax G c :=
  .mp (.mp (.mp (.thm (.orE a b c)) h1.intro) h2.intro) h

/-- Proof by contradiction. -/
theorem contra (h : Der Ax (.neg a :: G) .bot) : Der Ax G a := .mp (.thm (.dne a)) h.intro

theorem exfalso (h : Der Ax G .bot) : Der Ax G a :=
  contra (h.weak fun _ hx => .tail _ hx)

end Der

/-- Use a hypothesis: the formula is one of the first six entries of the context, up to
computing the shifts. -/
local macro "hyp" : term => `(Der.hyp (by first
  | exact .head _
  | exact .tail _ (.head _)
  | exact .tail _ (.tail _ (.head _))
  | exact .tail _ (.tail _ (.tail _ (.head _)))
  | exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  | exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))

variable {Ax : MFml → Prop}

/-! ## The switching lemma -/

/-- **The switching lemma.** Let `H` be a list of boxed formulas. If `H` and `□(g ∨ A)` give
`g`, and `H` and `□(g ∨ ¬A)` give `g`, then `H` alone gives `g`. In other words, where `g`
fails, the formula `A` cannot be switched on and off for ever. The only instance of
Grzegorczyk's axiom that is used is the one for `g ∨ A`. -/
theorem switching {H : List MFml} [Boxed H] {g A : MFml} (hAx : Ax (grz (.or g A)))
    (h1 : Der Ax (.box (.or g A) :: H) g) (h2 : Der Ax (.box (.or g (.neg A)) :: H) g) :
    Der Ax H g := by
  -- Write `B` for `g ∨ A`. First we show `□(B → □B) → B`.
  have h3 : Der Ax (.box (.imp (.or g A) (.box (.or g A))) :: H) (.or g A) := by
    -- If `A` holds, then so does `□B`, and hence `g`. So `g ∨ ¬A` holds, even with a box.
    have h : Der Ax (.box (.imp (.or g A) (.box (.or g A))) :: H) (.or g (.neg A)) := by
      refine .contra ?_
      have hnA : Der Ax (.neg (.or g (.neg A)) ::
          .box (.imp (.or g A) (.box (.or g A))) :: H) (.neg A) := by
        refine .intro (.mp (a := .or g (.neg A)) hyp (.orL ?_))
        exact h1.cut (.mp (a := .or g A) (.unbox hyp) (.orR hyp))
          fun x hx => .tail _ (.tail _ (.tail _ hx))
      exact .mp (a := .or g (.neg A)) hyp (.orR hnA)
    exact .orL (h2.cut (.nec h) fun x hx => .tail _ hx)
  -- Now the axiom gives `B`, necessitation gives `□B`, and `g` follows.
  exact h1.cut (.nec (.mp (.thm (.extra hAx)) (.nec (.intro h3)))) fun _ hx => hx

/-! ## The formula `Θ` -/

/-- The translation of `P x`, where `x` is the variable `i`. -/
abbrev p (i : Nat) : MFml := .box (.atom 0 [i])

/-- The translation of `Q x`, where `x` is the variable `i`. -/
abbrev q (i : Nat) : MFml := .box (.atom 1 [i])

/-- The sentence `A = ∃x(p x ∧ ¬q x)`. -/
abbrev A : MFml := .ex (.and (p 0) (.neg (q 0)))

/-- The translation of `∀x(Px → Qx)`. -/
abbrev X : MFml := .box (.all (.box (.imp (p 0) (q 0))))

/-- `D y`, the translation of `∀x(Px → Qx ∨ Py)`, where `y` is the variable `0`. -/
abbrev D : MFml := .box (.all (.box (.imp (p 0) (.or (q 0) (p 1)))))

/-- The translation of `∀y(∀x(Px → Qx ∨ Py) → Py)`. -/
abbrev Y : MFml := .box (.all (.box (.imp D (p 0))))

theorem T_Theta : T Theta = .box (.imp (.and (.box (.neg X)) (.box (.neg Y))) .bot) := rfl

/-- `□¬Y` and `□(⊥ ∨ A)` are contradictory. -/
theorem always_A : Der Ax [.box (.or .bot A), .box (.neg X), .box (.neg Y)] .bot := by
  refine .mp (a := Y) (.unbox hyp) (.boxAll (.contra ?_))
  -- Hypotheses: `¬p y`, `D y`, … Take `x` with `p x ∧ ¬q x` from `A`.
  refine .orE (a := .bot) (b := A) (.unbox hyp) hyp ?_
  refine .exE (a := .and (p 0) (.neg (q 0))) hyp ?_
  -- Now `x` is the variable `0` and `y` is the variable `1`.
  have hD : Der Ax (.and (p 0) (.neg (q 0)) :: [A, .neg (p 0), D, .box (.or .bot A),
      .box (.neg X), .box (.neg Y)].map MFml.sh) (.imp (p 0) (.or (q 0) (p 1))) :=
    .unbox (.allE (a := .box (.imp (p 0) (.or (q 0) (p 2)))) 0 (.unbox hyp))
  refine .orE (.mp hD (.andL (b := .neg (q 0)) hyp)) ?_ ?_
  · exact .mp (a := q 0) (.andR (a := p 0) hyp) hyp
  · exact .mp (a := p 1) hyp hyp

/-- `□¬X` and `□(⊥ ∨ ¬A)` are contradictory. -/
theorem never_A : Der Ax [.box (.or .bot (.neg A)), .box (.neg X), .box (.neg Y)] .bot := by
  refine .mp (a := X) (.unbox hyp) (.boxAll (.contra ?_))
  -- Hypotheses: `¬q x`, `p x`, … The first two give `A`.
  refine .orE (a := .bot) (b := .neg A) (.unbox hyp) hyp (.mp (a := A) hyp ?_)
  exact .mp (.thm (.exI _ 0)) (.andI (a := p 0) (b := .neg (q 0)) hyp hyp)

/-- `QS4` with a single instance of Grzegorczyk's axiom, for a sentence, proves the
translation of `Θ`. -/
theorem T_Theta_of_one_instance (hAx : Ax (grz (.or .bot A))) : MPrf Ax (T Theta) := by
  have h : Der Ax [.box (.neg X), .box (.neg Y)] .bot := switching hAx always_A never_A
  refine .nec (Der.closed (.intro ?_))
  show Der Ax [.and (.box (.neg X)) (.box (.neg Y))] .bot
  exact .mp (h.intro.cut (.andR (a := .box (.neg X)) hyp) (by simp))
    (.andL (b := .box (.neg Y)) hyp)

/-- McKinsey's axiom is enough: `QS4` with a single instance of it, for a sentence, proves the
translation of `Θ`. -/
theorem T_Theta_of_mck (hAx : Ax (mck A)) : MPrf Ax (T Theta) := by
  have h1 : Der Ax [.box (.neg X), .box (.neg Y)] (.neg (.box A)) :=
    .intro (always_A.cut (.nec (.orR (.unbox hyp))) fun _ hx => .tail _ hx)
  have h2 : Der Ax [.box (.neg X), .box (.neg Y)] (.neg (.box (.neg A))) :=
    .intro (never_A.cut (.nec (.orR (.unbox hyp))) fun _ hx => .tail _ hx)
  have h : Der Ax [.box (.neg X), .box (.neg Y)] .bot :=
    .mp (.mp (.thm (.extra hAx)) (.nec h2)) (.nec h1)
  refine .nec (Der.closed (.intro ?_))
  show Der Ax [.and (.box (.neg X)) (.box (.neg Y))] .bot
  exact .mp (h.intro.cut (.andR (a := .box (.neg X)) hyp) (by simp))
    (.andL (b := .box (.neg Y)) hyp)

/-! ## The formula `Θ₁` -/

/-- The translation of `¬¬P x`, where `x` is the variable `i`. -/
abbrev m (i : Nat) : MFml := .box (.neg (.box (.neg (p i))))

/-- The translation of `Γ = ∀x(¬¬Px → Px)`. -/
abbrev g : MFml := .box (.all (.box (.imp (m 0) (p 0))))

/-- `D₁ y`, the translation of `∀x(¬¬Px → Px ∨ ¬¬Py)`, where `y` is the variable `0`. -/
abbrev D1 : MFml := .box (.all (.box (.imp (m 0) (.or (p 0) (m 1)))))

/-- The translation of `∀y(∀x(¬¬Px → Px ∨ ¬¬Py) → ¬¬Py ∨ Γ)`. -/
abbrev Y1 : MFml := .box (.all (.box (.imp D1 (.or (m 0) g))))

/-- The sentence `A₁ = ∃x(m x ∧ ¬p x)`. -/
abbrev A1 : MFml := .ex (.and (m 0) (.neg (p 0)))

theorem T_Theta1 : T Theta1 = .box (.imp (.box (.imp Y1 g)) g) := rfl

/-- `□(g ∨ A₁)` and `□(Y₁ → g)` give `g`. -/
theorem always_A1 : Der Ax [.box (.or g A1), .box (.imp Y1 g)] g := by
  refine .mp (a := Y1) (.unbox hyp) (.boxAll ?_)
  -- Hypotheses: `D₁ y`, … We show `m y ∨ g`.
  refine .orE (a := g) (b := A1) (.unbox hyp) (.orR hyp) (.orL ?_)
  refine .exE (a := .and (m 0) (.neg (p 0))) hyp ?_
  have hD : Der Ax (.and (m 0) (.neg (p 0)) ::
      [A1, D1, .box (.or g A1), .box (.imp Y1 g)].map MFml.sh) (.imp (m 0) (.or (p 0) (m 1))) :=
    .unbox (.allE (a := .box (.imp (m 0) (.or (p 0) (m 2)))) 0 (.unbox hyp))
  refine .orE (.mp hD (.andL (b := .neg (p 0)) hyp)) (.exfalso ?_) hyp
  exact .mp (a := p 0) (.andR (a := m 0) hyp) hyp

/-- `□(g ∨ ¬A₁)` gives `g`. -/
theorem never_A1 : Der Ax [.box (.or g (.neg A1)), .box (.imp Y1 g)] g := by
  refine .boxAll (.orE (a := g) (b := .neg A1) (.unbox hyp) ?_ (.contra ?_))
  · -- `g` itself gives `m x → p x`.
    have hg : Der Ax (g :: m 0 :: [.box (.or g (.neg A1)), .box (.imp Y1 g)].map MFml.sh)
        (.imp (m 0) (p 0)) := .unbox (.allE (a := .box (.imp (m 0) (p 0))) 0 (.unbox hyp))
    exact .mp hg hyp
  · -- Hypotheses: `¬p x`, `¬A₁`, `m x`, … The first and the third give `A₁`.
    exact .mp (a := A1) hyp
      (.mp (.thm (.exI _ 0)) (.andI (a := m 0) (b := .neg (p 0)) hyp hyp))

/-- `QS4` with a single instance of Grzegorczyk's axiom, for a sentence, proves the
translation of `Θ₁`. -/
theorem T_Theta1_of_one_instance (hAx : Ax (grz (.or g A1))) : MPrf Ax (T Theta1) := by
  have h : Der Ax [.box (.imp Y1 g)] g := switching hAx always_A1 never_A1
  exact .nec (Der.closed (.intro h))

end QGrzCompanion
