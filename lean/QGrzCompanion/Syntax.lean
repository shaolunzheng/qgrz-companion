/-!
# Formulas, calculi and the Gödel translation

This file contains the definitions that have to be compared with the literature.

The language has predicate letters of all arities, individual variables, and no constants,
function symbols or equality. Variables are de Bruijn indices: in `all a` and `ex a` the
variable `0` of `a` is bound, and the variable `n + 1` of `a` is the variable `n` outside.
All connectives are primitive, in the intuitionistic and in the modal language.
-/

namespace QGrzCompanion

/-- The renaming that puts the variable `t` for the outermost bound variable. -/
def inst (t : Nat) : Nat → Nat
  | 0 => t
  | n + 1 => n

/-- A renaming, moved under a quantifier. -/
def up (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => f n + 1

/-! ## Intuitionistic predicate logic -/

/-- Intuitionistic formulas. -/
inductive IFml where
  | atom (p : Nat) (xs : List Nat)
  | bot
  | and (a b : IFml)
  | or (a b : IFml)
  | imp (a b : IFml)
  | all (a : IFml)
  | ex (a : IFml)

namespace IFml

/-- Rename the free variables. Bound variables are never captured. -/
def ren : (Nat → Nat) → IFml → IFml
  | f, atom p xs => atom p (xs.map f)
  | _, bot => bot
  | f, and a b => and (a.ren f) (b.ren f)
  | f, or a b => or (a.ren f) (b.ren f)
  | f, imp a b => imp (a.ren f) (b.ren f)
  | f, all a => all (a.ren (up f))
  | f, ex a => ex (a.ren (up f))

abbrev neg (a : IFml) : IFml := imp a bot

end IFml

/-- A Hilbert calculus for intuitionistic predicate logic with a set `Ax` of extra axioms.
In `allD` and `exD` the renaming `Nat.succ` expresses that the bound variable does not
occur free in `b`. -/
inductive IPrf (Ax : IFml → Prop) : IFml → Prop
  | extra {a} : Ax a → IPrf Ax a
  | k (a b) : IPrf Ax (.imp a (.imp b a))
  | s (a b c) : IPrf Ax (.imp (.imp a (.imp b c)) (.imp (.imp a b) (.imp a c)))
  | andI (a b) : IPrf Ax (.imp a (.imp b (.and a b)))
  | andL (a b) : IPrf Ax (.imp (.and a b) a)
  | andR (a b) : IPrf Ax (.imp (.and a b) b)
  | orL (a b) : IPrf Ax (.imp a (.or a b))
  | orR (a b) : IPrf Ax (.imp b (.or a b))
  | orE (a b c) : IPrf Ax (.imp (.imp a c) (.imp (.imp b c) (.imp (.or a b) c)))
  | botE (a) : IPrf Ax (.imp .bot a)
  | allE (a t) : IPrf Ax (.imp (.all a) (a.ren (inst t)))
  | allD (a b) : IPrf Ax (.imp (.all (.imp (b.ren Nat.succ) a)) (.imp b (.all a)))
  | exI (a t) : IPrf Ax (.imp (a.ren (inst t)) (.ex a))
  | exD (a b) : IPrf Ax (.imp (.all (.imp a (b.ren Nat.succ))) (.imp (.ex a) b))
  | mp {a b} : IPrf Ax (.imp a b) → IPrf Ax a → IPrf Ax b
  | gen {a} : IPrf Ax a → IPrf Ax (.all a)

/-- Intuitionistic predicate logic. -/
def QInt : IFml → Prop := IPrf fun _ => False

/-- The axioms of linearity and of constant domains. -/
inductive LinCD : IFml → Prop
  | lin (a b) : LinCD (.or (.imp a b) (.imp b a))
  | cd (a b) : LinCD (.imp (.all (.or a (b.ren Nat.succ))) (.or (.all a) b))

/-- `QLC.CD`: intuitionistic predicate logic with linearity and constant domains. -/
def QLCCD : IFml → Prop := IPrf LinCD

/-! ## Modal predicate logic -/

/-- Modal formulas. -/
inductive MFml where
  | atom (p : Nat) (xs : List Nat)
  | bot
  | and (a b : MFml)
  | or (a b : MFml)
  | imp (a b : MFml)
  | all (a : MFml)
  | ex (a : MFml)
  | box (a : MFml)

namespace MFml

/-- Rename the free variables. Bound variables are never captured. -/
def ren : (Nat → Nat) → MFml → MFml
  | f, atom p xs => atom p (xs.map f)
  | _, bot => bot
  | f, and a b => and (a.ren f) (b.ren f)
  | f, or a b => or (a.ren f) (b.ren f)
  | f, imp a b => imp (a.ren f) (b.ren f)
  | f, all a => all (a.ren (up f))
  | f, ex a => ex (a.ren (up f))
  | f, box a => box (a.ren f)

abbrev neg (a : MFml) : MFml := imp a bot

/-- Shift all free variables by one. -/
abbrev sh (a : MFml) : MFml := a.ren Nat.succ

end MFml

/-- A Hilbert calculus for the predicate logic `QS4` with a set `Ax` of extra axioms:
classical predicate logic, the axioms of `S4`, and the rules modus ponens, generalization
and necessitation. The Barcan formula is not an axiom. -/
inductive MPrf (Ax : MFml → Prop) : MFml → Prop
  | extra {a} : Ax a → MPrf Ax a
  | k (a b) : MPrf Ax (.imp a (.imp b a))
  | s (a b c) : MPrf Ax (.imp (.imp a (.imp b c)) (.imp (.imp a b) (.imp a c)))
  | andI (a b) : MPrf Ax (.imp a (.imp b (.and a b)))
  | andL (a b) : MPrf Ax (.imp (.and a b) a)
  | andR (a b) : MPrf Ax (.imp (.and a b) b)
  | orL (a b) : MPrf Ax (.imp a (.or a b))
  | orR (a b) : MPrf Ax (.imp b (.or a b))
  | orE (a b c) : MPrf Ax (.imp (.imp a c) (.imp (.imp b c) (.imp (.or a b) c)))
  | dne (a) : MPrf Ax (.imp (.neg (.neg a)) a)
  | allE (a t) : MPrf Ax (.imp (.all a) (a.ren (inst t)))
  | allD (a b) : MPrf Ax (.imp (.all (.imp (b.ren Nat.succ) a)) (.imp b (.all a)))
  | exI (a t) : MPrf Ax (.imp (a.ren (inst t)) (.ex a))
  | exD (a b) : MPrf Ax (.imp (.all (.imp a (b.ren Nat.succ))) (.imp (.ex a) b))
  | boxK (a b) : MPrf Ax (.imp (.box (.imp a b)) (.imp (.box a) (.box b)))
  | boxT (a) : MPrf Ax (.imp (.box a) a)
  | box4 (a) : MPrf Ax (.imp (.box a) (.box (.box a)))
  | mp {a b} : MPrf Ax (.imp a b) → MPrf Ax a → MPrf Ax b
  | gen {a} : MPrf Ax a → MPrf Ax (.all a)
  | nec {a} : MPrf Ax a → MPrf Ax (.box a)

/-- The predicate logic `QS4`. -/
def QS4 : MFml → Prop := MPrf fun _ => False

/-- Grzegorczyk's axiom `□(□(a → □a) → a) → a` for the formula `a`. -/
def grz (a : MFml) : MFml := .imp (.box (.imp (.box (.imp a (.box a))) a)) a

/-- McKinsey's axiom `□◇a → ◇□a` for the formula `a`, with `◇ = ¬□¬`. -/
def mck (a : MFml) : MFml := .imp (.box (.neg (.box (.neg a)))) (.neg (.box (.neg (.box a))))

/-- The predicate logic `QS4.1`: `QS4` with McKinsey's axiom for all formulas. -/
def QS41 : MFml → Prop := MPrf fun b => ∃ a, b = mck a

/-- The predicate Grzegorczyk logic: `QS4` with Grzegorczyk's axiom for all formulas. -/
def QGrz : MFml → Prop := MPrf fun b => ∃ a, b = grz a

/-! ## The Gödel translation -/

/-- The Gödel translation. -/
def T : IFml → MFml
  | .atom p xs => .box (.atom p xs)
  | .bot => .bot
  | .and a b => .and (T a) (T b)
  | .or a b => .or (T a) (T b)
  | .imp a b => .box (.imp (T a) (T b))
  | .all a => .box (.all (T a))
  | .ex a => .ex (T a)

/-- `M` is a modal companion of `L` if `T` embeds `L` faithfully into `M`. -/
def IsModalCompanion (M : MFml → Prop) (L : IFml → Prop) : Prop :=
  ∀ a, L a ↔ M (T a)

/-! ## The two formulas -/

/-- The atom `P x`, where `x` is the variable `i`. -/
abbrev P (i : Nat) : IFml := .atom 0 [i]

/-- The atom `Q x`, where `x` is the variable `i`. -/
abbrev Q (i : Nat) : IFml := .atom 1 [i]

/-- `Θ = ¬(¬∀x(Px → Qx) ∧ ¬∀y(∀x(Px → Qx ∨ Py) → Py))` -/
def Theta : IFml :=
  .neg (.and
    (.neg (.all (.imp (P 0) (Q 0))))
    (.neg (.all (.imp (.all (.imp (P 0) (.or (Q 0) (P 1)))) (P 0)))))

/-- `¬¬P x`, where `x` is the variable `i`. -/
abbrev NNP (i : Nat) : IFml := .neg (.neg (P i))

/-- `Γ = ∀x(¬¬Px → Px)` -/
def Gamma : IFml := .all (.imp (NNP 0) (P 0))

/-- `Θ₁ = (∀y(∀x(¬¬Px → Px ∨ ¬¬Py) → ¬¬Py ∨ Γ) → Γ) → Γ`, with one unary letter only. -/
def Theta1 : IFml :=
  .imp (.imp
    (.all (.imp (.all (.imp (NNP 0) (.or (P 0) (NNP 1)))) (.or (NNP 0) Gamma)))
    Gamma) Gamma

end QGrzCompanion
