import QGrzCompanion.Derivation

/-!
# The easy direction of the embedding

If `QInt` proves `a`, then `QS4`, and hence `QGrz`, proves `T a`. This is well known. It is
proved here as a check that the calculi and the translation are defined correctly.
-/

namespace QGrzCompanion

/-! ## Renamings -/

theorem up_comp (f h : Nat → Nat) : (fun n => up h (up f n)) = up fun n => h (f n) := by
  funext n; cases n <;> rfl

theorem up_id : (up fun n => n) = fun n => n := by
  funext n; cases n <;> rfl

theorem MFml.ren_ren : ∀ (a : MFml) (f h : Nat → Nat), (a.ren f).ren h = a.ren fun n => h (f n)
  | atom p xs, f, h => by simp only [ren, List.map_map]; rfl
  | bot, _, _ => rfl
  | and a b, f, h => by simp only [ren, ren_ren a, ren_ren b]
  | or a b, f, h => by simp only [ren, ren_ren a, ren_ren b]
  | imp a b, f, h => by simp only [ren, ren_ren a, ren_ren b]
  | all a, f, h => by simp only [ren, ren_ren a, up_comp]
  | ex a, f, h => by simp only [ren, ren_ren a, up_comp]
  | box a, f, h => by simp only [ren, ren_ren a]

theorem MFml.ren_id : ∀ a : MFml, a.ren (fun n => n) = a
  | atom p xs => by simp [ren]
  | bot => rfl
  | and a b => by simp only [ren, ren_id a, ren_id b]
  | or a b => by simp only [ren, ren_id a, ren_id b]
  | imp a b => by simp only [ren, ren_id a, ren_id b]
  | all a => by simp only [ren, up_id, ren_id a]
  | ex a => by simp only [ren, up_id, ren_id a]
  | box a => by simp only [ren, ren_id a]

/-- Shifting the free variables of `∀x a` or `∃x a` and then putting `x` for the bound
variable gives back `a`. -/
theorem MFml.ren_up_inst (a : MFml) : (a.ren (up Nat.succ)).ren (inst 0) = a := by
  have h : (fun n => inst 0 (up Nat.succ n)) = fun n => n := by funext n; cases n <;> rfl
  rw [ren_ren, h, ren_id]

theorem T_ren : ∀ (a : IFml) (f : Nat → Nat), T (a.ren f) = (T a).ren f
  | .atom _ _, _ => rfl
  | .bot, _ => rfl
  | .and a b, f => by simp only [IFml.ren, T, MFml.ren, T_ren a, T_ren b]
  | .or a b, f => by simp only [IFml.ren, T, MFml.ren, T_ren a, T_ren b]
  | .imp a b, f => by simp only [IFml.ren, T, MFml.ren, T_ren a, T_ren b]
  | .all a, f => by simp only [IFml.ren, T, MFml.ren, T_ren a]
  | .ex a, f => by simp only [IFml.ren, T, MFml.ren, T_ren a]

/-! ## Translated formulas are persistent -/

namespace Der

/-- Use a hypothesis. -/
local macro "hyp" : term => `(Der.hyp (by first
  | exact .head _
  | exact .tail _ (.head _)
  | exact .tail _ (.tail _ (.head _))))

variable {Ax : MFml → Prop} {G : List MFml}

theorem use1 {a c : MFml} (h : Der Ax [a] c) (ha : Der Ax G a) : Der Ax G c :=
  h.cut ha (by simp)

theorem use2 {a b c : MFml} (h : Der Ax [a, b] c) (ha : Der Ax G a) (hb : Der Ax G b) :
    Der Ax G c :=
  .mp (h.intro.use1 hb) ha

/-- `T a → □T a` -/
theorem persist : ∀ a : IFml, Der Ax [] (.imp (T a) (.box (T a)))
  | .atom _ _ | .imp _ _ | .all _ => .thm (.box4 _)
  | .bot => .intro (.exfalso hyp)
  | .and a b =>
      have h : Der Ax [.box (T a), .box (T b)] (.box (.and (T a) (T b))) :=
        .nec (.andI (.unbox hyp) (.unbox hyp))
      .intro (h.use2 (.mp ((persist a).weak (by simp)) (.andL (b := T b) hyp))
        (.mp ((persist b).weak (by simp)) (.andR (a := T a) hyp)))
  | .or a b =>
      have h1 : Der Ax [.box (T a)] (.box (.or (T a) (T b))) := .nec (.orL (.unbox hyp))
      have h2 : Der Ax [.box (T b)] (.box (.or (T a) (T b))) := .nec (.orR (.unbox hyp))
      .intro (.orE (a := T a) (b := T b) hyp
        (h1.use1 (.mp ((persist a).weak (by simp)) hyp))
        (h2.use1 (.mp ((persist b).weak (by simp)) hyp)))
  | .ex a => by
      refine .intro (.exE (a := T a) hyp ?_)
      have h : Der Ax [.box (T a)] (.box (T (.ex a)).sh) := by
        refine .nec (.mp (.thm (.exI _ 0)) ?_)
        rw [MFml.ren_up_inst]
        exact .unbox hyp
      exact h.use1 (.mp ((persist a).weak (by simp)) hyp)

theorem box {a : IFml} (h : Der Ax G (T a)) : Der Ax G (.box (T a)) :=
  .mp ((persist a).weak (by simp)) h

/-! ## Natural deduction for translated formulas -/

theorem impI [Boxed G] {a b : IFml} (h : Der Ax (.box (T a) :: G) (T b)) :
    Der Ax G (T (.imp a b)) :=
  .nec (.intro (h.cut (.box hyp) fun _ hx => .tail _ hx))

theorem impE {a b : IFml} (h : Der Ax G (T (.imp a b))) (ha : Der Ax G (T a)) : Der Ax G (T b) :=
  .mp (.unbox h) ha

theorem allI [Boxed G] {a : IFml} (h : Der Ax (G.map MFml.sh) (T a)) : Der Ax G (T (.all a)) :=
  .nec (.gen h)

theorem allE' {a : IFml} (t : Nat) (h : Der Ax G (T (.all a))) :
    Der Ax G (T (a.ren (inst t))) := by
  rw [T_ren]; exact .allE t (.unbox h)

/-- Instantiate a shifted universal hypothesis with the variable `0`. -/
theorem allE0 {a : IFml} (h : Der Ax G (T (.all a)).sh) : Der Ax G (T a) := by
  have := Der.allE 0 (Der.unbox h)
  rwa [MFml.ren_up_inst] at this

end Der

/-- Use a hypothesis of the form `□T a`. -/
local macro "hyp" : term => `(Der.unbox (Der.hyp (by first
  | exact .head _
  | exact .tail _ (.head _)
  | exact .tail _ (.tail _ (.head _)))))

open Der in
/-- **The easy direction.** `T` maps theorems of `QInt` to theorems of `QS4`. -/
theorem qs4_of_qint {a} (h : QInt a) : QS4 (T a) := by
  suffices ∀ {a}, QInt a → Der (fun _ => False) [] (T a) from (this h).closed
  intro a h
  induction h with
  | extra h => exact h.elim
  | k a b => exact impI (impI hyp)
  | s a b c =>
    exact impI (a := .imp a (.imp b c)) (impI (a := .imp a b) (impI (a := a)
      (impE (a := b) (impE (a := a) hyp hyp) (impE (a := a) hyp hyp))))
  | andI a b => exact impI (impI (.andI hyp hyp))
  | andL a b => exact impI (a := .and a b) (.andL (b := T b) hyp)
  | andR a b => exact impI (a := .and a b) (.andR (a := T a) hyp)
  | orL a b => exact impI (b := .or a b) (.orL hyp)
  | orR a b => exact impI (b := .or a b) (.orR hyp)
  | orE a b c =>
    refine impI (a := .imp a c) (impI (a := .imp b c) (impI (a := .or a b)
      (.orE (a := T a) (b := T b) hyp ?_ ?_)))
    · exact impE (a := a) (.unbox (.hyp (.tail _ (.tail _ (.tail _ (.head _)))))) (.hyp (.head _))
    · exact impE (a := b) (.unbox (.hyp (.tail _ (.tail _ (.head _))))) (.hyp (.head _))
  | botE a => exact impI (a := .bot) (.exfalso hyp)
  | allE a t => exact impI (a := .all a) (allE' t hyp)
  | allD a b =>
    refine impI (a := .all (.imp (b.ren Nat.succ) a)) (impI (a := b) (allI ?_))
    refine impE (a := b.ren Nat.succ) (allE0 (a := .imp (b.ren Nat.succ) a) hyp) ?_
    rw [T_ren]; exact hyp
  | exI a t =>
    refine impI (b := .ex a) (.mp (.thm (.exI (T a) t)) ?_)
    rw [← T_ren]; exact hyp
  | exD a b =>
    refine impI (a := .all (.imp a (b.ren Nat.succ))) (impI (a := .ex a)
      (.exE (a := T a) hyp ?_))
    rw [MFml.sh, ← T_ren]
    exact impE (a := a) (allE0 (a := .imp a (b.ren Nat.succ))
      (.unbox (.hyp (.tail _ (.tail _ (.head _)))))) (.hyp (.head _))
  | mp _ _ ih1 ih2 => exact impE ih1 ih2
  | gen _ ih => exact allI ih

/-- More axioms prove more theorems. -/
theorem MPrf.mono {Ax Ax' : MFml → Prop} (hAx : ∀ a, Ax a → Ax' a) {a} (h : MPrf Ax a) :
    MPrf Ax' a := by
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

/-- `T` maps theorems of `QInt` to theorems of `QGrz`. -/
theorem qgrz_of_qint {a} (h : QInt a) : QGrz (T a) :=
  (qs4_of_qint h).mono fun _ h => h.elim

end QGrzCompanion
