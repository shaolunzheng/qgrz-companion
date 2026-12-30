/-!
# The monadic Grzegorczyk logic is not a maximal modal companion

This file is about formulas with one individual variable. They correspond to the logics
`MIPC` (intuitionistic) and `MGrz` (modal). By the finite model property, `MGrz` consists of
the formulas that are valid in all finite partially ordered frames. This is `L0` below.

We define a logic `L1` that contains `L0` and a further formula `J`. The formula `J` does not
belong to `L0`, but `L0` and `L1` contain the same translations of intuitionistic formulas
(`theorem8`). So `MGrz` is not a maximal modal companion of `MIPC`.

This file does not depend on the rest of the project.
-/

namespace Monadic

/-- Modal formulas with one individual variable. The atoms are unary, and `all` is the
quantifier. -/
inductive Fml where
  | atom (p : Nat)
  | bot
  | and (a b : Fml)
  | or (a b : Fml)
  | imp (a b : Fml)
  | box (a : Fml)
  | all (a : Fml)

/-- Intuitionistic formulas with one individual variable. -/
inductive IFml where
  | atom (p : Nat)
  | bot
  | and (a b : IFml)
  | or (a b : IFml)
  | imp (a b : IFml)
  | all (a : IFml)
  | ex (a : IFml)

namespace Fml

abbrev neg (a : Fml) : Fml := imp a bot
/-- `◇a` -/
abbrev dia (a : Fml) : Fml := neg (box (neg a))
/-- `∃x a` -/
abbrev ex (a : Fml) : Fml := neg (all (neg a))

/-- Substitution. -/
def subst (f : Nat → Fml) : Fml → Fml
  | atom p => f p
  | bot => bot
  | and a b => and (a.subst f) (b.subst f)
  | or a b => or (a.subst f) (b.subst f)
  | imp a b => imp (a.subst f) (b.subst f)
  | box a => box (a.subst f)
  | all a => all (a.subst f)

end Fml

/-- The Gödel translation. -/
def T : IFml → Fml
  | .atom p => .box (.atom p)
  | .bot => .bot
  | .and a b => .and (T a) (T b)
  | .or a b => .or (T a) (T b)
  | .imp a b => .box (.imp (T a) (T b))
  | .all a => .box (.all (T a))
  | .ex a => .ex (T a)

/-- A finite partially ordered frame. The points are pairs of a world and an individual, `R`
is the order, and `E` relates the individuals of the same world. -/
structure Frame where
  W : Type
  R : W → W → Prop
  E : W → W → Prop
  refl : ∀ x, R x x
  trans : ∀ {x y z}, R x y → R y z → R x z
  antisymm : ∀ {x y}, R x y → R y x → x = y
  erefl : ∀ x, E x x
  esymm : ∀ {x y}, E x y → E y x
  etrans : ∀ {x y z}, E x y → E y z → E x z
  comm : ∀ {x y z}, E x y → R y z → ∃ u, R x u ∧ E u z
  points : List W
  mem_points : ∀ x, x ∈ points

/-- Truth at a point. -/
def Sat (F : Frame) (V : Nat → F.W → Prop) : Fml → F.W → Prop
  | .atom p, x => V p x
  | .bot, _ => False
  | .and a b, x => Sat F V a x ∧ Sat F V b x
  | .or a b, x => Sat F V a x ∨ Sat F V b x
  | .imp a b, x => Sat F V a x → Sat F V b x
  | .box a, x => ∀ y, F.R x y → Sat F V a y
  | .all a, x => ∀ y, F.E x y → Sat F V a y

def Valid (F : Frame) (a : Fml) : Prop := ∀ V x, Sat F V a x

variable {F : Frame} {V : Nat → F.W → Prop}

theorem sat_dia {a : Fml} {x : F.W} : Sat F V (.dia a) x ↔ ∃ y, F.R x y ∧ Sat F V a y :=
  ⟨fun h => Classical.byContradiction fun hn => h fun y hy ha => hn ⟨y, hy, ha⟩,
    fun ⟨y, hy, ha⟩ h => h y hy ha⟩

theorem sat_ex {a : Fml} {x : F.W} : Sat F V (.ex a) x ↔ ∃ y, F.E x y ∧ Sat F V a y :=
  ⟨fun h => Classical.byContradiction fun hn => h fun y hy ha => hn ⟨y, hy, ha⟩,
    fun ⟨y, hy, ha⟩ h => h y hy ha⟩

theorem sat_subst (f : Nat → Fml) : ∀ (a : Fml) (x : F.W),
    Sat F V (a.subst f) x ↔ Sat F (fun p => Sat F V (f p)) a x
  | .atom _, _ => Iff.rfl
  | .bot, _ => Iff.rfl
  | .and a b, x => and_congr (sat_subst f a x) (sat_subst f b x)
  | .or a b, x => or_congr (sat_subst f a x) (sat_subst f b x)
  | .imp a b, x => imp_congr (sat_subst f a x) (sat_subst f b x)
  | .box a, _ => forall_congr' fun y => imp_congr Iff.rfl (sat_subst f a y)
  | .all a, _ => forall_congr' fun y => imp_congr Iff.rfl (sat_subst f a y)

/-- Translated formulas stay true when we move up. -/
theorem persist : ∀ (a : IFml) {x y : F.W}, F.R x y → Sat F V (T a) x → Sat F V (T a) y
  | .atom _, _, _, h, H => fun z hz => H z (F.trans h hz)
  | .bot, _, _, _, H => H
  | .and a b, _, _, h, H => ⟨persist a h H.1, persist b h H.2⟩
  | .or a b, _, _, h, H => H.imp (persist a h) (persist b h)
  | .imp _ _, _, _, h, H => fun z hz => H z (F.trans h hz)
  | .all _, _, _, h, H => fun z hz => H z (F.trans h hz)
  | .ex a, x, y, h, H => by
      obtain ⟨z, hz, H⟩ := sat_ex.1 H
      obtain ⟨u, hu, hy⟩ := F.comm (F.esymm hz) h
      exact sat_ex.2 ⟨u, F.esymm hy, persist a hu H⟩

/-! ## Finite orders -/

/-- Induction from above. -/
theorem up_induction {P : F.W → Prop} (h : ∀ x, (∀ y, F.R x y → y ≠ x → P y) → P x) : ∀ x, P x := by
  classical
  let c : F.W → Nat := fun x => (F.points.filter fun y => decide (F.R x y)).length
  have len : ∀ (l : List F.W) (p q : F.W → Prop), (∀ y, q y → p y) → (∃ y, y ∈ l ∧ p y ∧ ¬ q y) →
      (l.filter fun y => decide (q y)).length < (l.filter fun y => decide (p y)).length := by
    intro l p q hpq
    have le : ∀ l : List F.W, (l.filter fun y => decide (q y)).length ≤ (l.filter fun y => decide (p y)).length := by
      intro l
      induction l with
      | nil => exact Nat.le_refl _
      | cons a l ih =>
        by_cases hq : q a
        · simpa [List.filter_cons, hq, hpq a hq] using ih
        · by_cases hp : p a
          · simpa [List.filter_cons, hq, hp] using Nat.le_succ_of_le ih
          · simpa [List.filter_cons, hq, hp] using ih
    induction l with
    | nil => exact fun ⟨_, h, _⟩ => nomatch h
    | cons a l ih =>
      rintro ⟨y, hy, h1, h2⟩
      cases hy with
      | head => simpa [List.filter_cons, h1, h2] using Nat.lt_succ_of_le (le l)
      | tail _ hy =>
        have ih := ih ⟨y, hy, h1, h2⟩
        by_cases hq : q a
        · simpa [List.filter_cons, hq, hpq a hq] using ih
        · by_cases hp : p a
          · simpa [List.filter_cons, hq, hp] using Nat.lt_succ_of_lt ih
          · simpa [List.filter_cons, hq, hp] using ih
  have : ∀ n x, c x < n → P x := by
    intro n
    induction n with
    | zero => exact fun x h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro x hx
      refine h x fun y hxy hne => ih y (Nat.lt_of_lt_of_le ?_ (Nat.le_of_lt_succ hx))
      exact len F.points (F.R x) (F.R y) (fun z hz => F.trans hxy hz)
        ⟨x, F.mem_points x, F.refl x, fun hyx => hne (F.antisymm hyx hxy)⟩
  exact fun x => this _ x (Nat.lt_succ_self _)

/-- There is a maximal point above every point. -/
theorem exists_max (x : F.W) : ∃ m, F.R x m ∧ ∀ z, F.R m z → z = m := by
  refine up_induction (P := fun x => ∃ m, F.R x m ∧ ∀ z, F.R m z → z = m) (fun x ih => ?_) x
  by_cases h : ∃ y, F.R x y ∧ y ≠ x
  · obtain ⟨y, hy, hne⟩ := h
    obtain ⟨m, hm, h⟩ := ih y hy hne
    exact ⟨m, F.trans hy hm, h⟩
  · exact ⟨x, F.refl x, fun z hz => Classical.byContradiction fun hne => h ⟨z, hz, hne⟩⟩

/-- The world of `k` is final: nothing in it sees another world. -/
def Final (F : Frame) (k : F.W) : Prop := ∀ x z, F.E x k → F.R x z → F.E z k

/-- There is a final world above every point. -/
theorem exists_final (x : F.W) : ∃ k, F.R x k ∧ Final F k := by
  refine up_induction (P := fun x => ∃ k, F.R x k ∧ Final F k) (fun x ih => ?_) x
  by_cases h : Final F x
  · exact ⟨x, F.refl x, h⟩
  · obtain ⟨u, hu, hne⟩ : ∃ u, F.R x u ∧ ¬ F.E u x := by
      refine Classical.byContradiction fun hn => h fun y z hy hz => ?_
      obtain ⟨u, hu, huz⟩ := F.comm (F.esymm hy) hz
      exact F.etrans (F.esymm huz) (Classical.byContradiction fun he => hn ⟨u, hu, he⟩)
    obtain ⟨k, hk, h⟩ := ih u hu fun e => hne (e ▸ F.erefl _)
    exact ⟨k, F.trans hu hk, h⟩

/-! ## The new frame -/

/-- The points that get a copy: the maximal points of those final worlds in which not all
points are maximal. -/
def Cp (F : Frame) (m : F.W) : Prop :=
  (∀ z, F.R m z → z = m) ∧ Final F m ∧ ∃ x z, F.E x m ∧ F.R x z ∧ z ≠ x

/-- Below each such world we put a new world with copies of its maximal points. A point outside
of the final world sees the copies of the maximal points that it sees. -/
noncomputable def ins (F : Frame) : Frame where
  W := F.W ⊕ {m // Cp F m}
  R
    | .inl x, .inl y => F.R x y
    | .inl x, .inr m => F.R x m.1 ∧ ¬ F.E x m.1
    | .inr m, .inl y => y = m.1
    | .inr m, .inr n => m = n
  E
    | .inl x, .inl y => F.E x y
    | .inr m, .inr n => F.E m.1 n.1
    | _, _ => False
  refl x := by cases x with
    | inl x => exact F.refl x
    | inr m => rfl
  trans {x y z} h1 h2 := by
    match x, y, z, h1, h2 with
    | .inl x, .inl y, .inl z, h1, h2 => exact F.trans h1 h2
    | .inl x, .inl y, .inr m, h1, h2 =>
      exact ⟨F.trans h1 h2.1, fun he => h2.2 (m.2.2.1 x y he h1)⟩
    | .inl _, .inr m, .inl z, h1, h2 => exact (show z = m.1 from h2) ▸ h1.1
    | .inl _, .inr m, .inr n, h1, h2 => exact (show m = n from h2) ▸ h1
    | .inr m, .inl y, .inl z, h1, h2 =>
      have h1 : y = m.1 := h1
      subst h1; exact m.2.1 z h2
    | .inr m, .inl y, .inr n, h1, h2 =>
      have h1 : y = m.1 := h1
      subst h1
      exact absurd (m.2.1 _ h2.1 ▸ F.erefl _) h2.2
    | .inr m, .inr n, .inl z, h1, h2 => exact (show m = n from h1) ▸ h2
    | .inr m, .inr n, .inr k, h1, h2 => exact (show m = n from h1).trans h2
  antisymm {x y} h1 h2 := by
    match x, y, h1, h2 with
    | .inl x, .inl y, h1, h2 => exact congrArg _ (F.antisymm h1 h2)
    | .inl x, .inr m, h1, h2 =>
      have h2 : x = m.1 := h2
      exact absurd (h2 ▸ F.erefl _) h1.2
    | .inr m, .inl y, h1, h2 =>
      have h1 : y = m.1 := h1
      exact absurd (h1 ▸ F.erefl _) h2.2
    | .inr m, .inr n, h1, _ => exact congrArg _ h1
  erefl x := by cases x with
    | inl x => exact F.erefl x
    | inr m => exact F.erefl m.1
  esymm {x y} h := by
    match x, y, h with
    | .inl _, .inl _, h => exact F.esymm h
    | .inr _, .inr _, h => exact F.esymm h
  etrans {x y z} h1 h2 := by
    match x, y, z, h1, h2 with
    | .inl _, .inl _, .inl _, h1, h2 => exact F.etrans h1 h2
    | .inr _, .inr _, .inr _, h1, h2 => exact F.etrans h1 h2
  comm {x y z} h1 h2 := by
    match x, y, z, h1, h2 with
    | .inl x, .inl y, .inl z, h1, h2 =>
      obtain ⟨u, hu, h⟩ := F.comm h1 h2; exact ⟨.inl u, hu, h⟩
    | .inl x, .inl y, .inr m, h1, h2 =>
      obtain ⟨u, hu, h⟩ := F.comm h1 h2.1
      obtain ⟨n, hn, hmax⟩ := exists_max u
      have hnm : F.E n m.1 := m.2.2.1 u n h hn
      have hc : Cp F n := by
        refine ⟨hmax, fun a b ha hb => F.etrans (m.2.2.1 a b (F.etrans ha hnm) hb) (F.esymm hnm), ?_⟩
        obtain ⟨a, b, ha, hb⟩ := m.2.2.2
        exact ⟨a, b, F.etrans ha (F.esymm hnm), hb⟩
      exact ⟨.inr ⟨n, hc⟩, ⟨F.trans hu hn, fun he => h2.2 (F.etrans (F.etrans (F.esymm h1) he) hnm)⟩, hnm⟩
    | .inr m, .inr n, .inl z, h1, h2 =>
      exact ⟨.inl m.1, rfl, (show z = n.1 from h2) ▸ h1⟩
    | .inr m, .inr n, .inr k, h1, h2 => exact ⟨.inr m, rfl, (show n = k from h2) ▸ h1⟩
  points := by
    classical
    exact F.points.map .inl ++ F.points.filterMap fun m => if h : Cp F m then some (.inr ⟨m, h⟩) else none
  mem_points x := by
    cases x with
    | inl x => exact List.mem_append_left _ (List.mem_map_of_mem (F.mem_points x))
    | inr m =>
      refine List.mem_append_right _ (List.mem_filterMap.2 ⟨m.1, F.mem_points _, ?_⟩)
      simp [m.2]

/-- Send every copy to its original. -/
def orig : (ins F).W → F.W
  | .inl x => x
  | .inr m => m.1

theorem orig_R : ∀ {x y : (ins F).W}, (ins F).R x y → F.R (orig x) (orig y)
  | .inl _, .inl _, h => h
  | .inl _, .inr _, h => h.1
  | .inr m, .inl y, h => (show y = m.1 from h) ▸ F.refl _
  | .inr m, .inr n, h => (show m = n from h) ▸ F.refl _

theorem orig_E : ∀ {x y : (ins F).W}, (ins F).E x y → F.E (orig x) (orig y)
  | .inl _, .inl _, h => h
  | .inr _, .inr _, h => h

theorem R_orig : ∀ (x : (ins F).W) {y : F.W}, F.R (orig x) y → (ins F).R x (.inl y)
  | .inl _, _, h => h
  | .inr m, _, h => m.2.1 _ h

/-- The new frame does not change the truth of translated formulas. -/
theorem sat_ins : ∀ (a : IFml) (x : (ins F).W),
    Sat (ins F) (fun p y => V p (orig y)) (T a) x ↔ Sat F V (T a) (orig x)
  | .atom _, x => ⟨fun h y hy => h (.inl y) (R_orig x hy), fun h y hy => h _ (orig_R hy)⟩
  | .bot, _ => Iff.rfl
  | .and a b, x => and_congr (sat_ins a x) (sat_ins b x)
  | .or a b, x => or_congr (sat_ins a x) (sat_ins b x)
  | .imp a b, x =>
      ⟨fun h y hy ha => (sat_ins b (.inl y)).1 (h (.inl y) (R_orig x hy) ((sat_ins a (.inl y)).2 ha)),
        fun h y hy ha => (sat_ins b y).2 (h _ (orig_R hy) ((sat_ins a y).1 ha))⟩
  | .all a, x =>
      ⟨fun h y hy z hz => (sat_ins a (.inl z)).1 (h (.inl y) (R_orig x hy) (.inl z) hz),
        fun h y hy z hz => (sat_ins a z).2 (h _ (orig_R hy) _ (orig_E hz))⟩
  | .ex a, x => by
      refine sat_ex.trans (Iff.trans ?_ sat_ex.symm)
      constructor
      · exact fun ⟨y, hy, ha⟩ => ⟨_, orig_E hy, (sat_ins a y).1 ha⟩
      · rintro ⟨y, hy, ha⟩
        cases x with
        | inl x => exact ⟨.inl y, hy, (sat_ins a (.inl y)).2 ha⟩
        | inr m =>
          have hy : F.E m.1 y := hy
          obtain ⟨n, hn, hmax⟩ := exists_max y
          have hnm : F.E n m.1 := m.2.2.1 y n (F.esymm hy) hn
          have hc : Cp F n := by
            refine ⟨hmax, fun a b ha hb => F.etrans (m.2.2.1 a b (F.etrans ha hnm) hb) (F.esymm hnm), ?_⟩
            obtain ⟨a, b, ha, hb⟩ := m.2.2.2
            exact ⟨a, b, F.etrans ha (F.esymm hnm), hb⟩
          exact ⟨.inr ⟨n, hc⟩, F.esymm hnm, (sat_ins a (.inr ⟨n, hc⟩)).2 (persist a hn ha)⟩

/-! ## The formula `J` -/

abbrev a0 : Fml := .atom 0
abbrev a1 : Fml := .atom 1
abbrev a2 : Fml := .atom 2
abbrev a3 : Fml := .atom 3

/-- Everywhere above, a point of type `0` sees a point of type `1`, this one sees a point of
type `2`, and this one a point of type `3`. The worlds of the last three types contain a point
of type `1`, and no point of type `0` is above them. -/
def D : Fml :=
  .and (.or a0 (.or a1 (.or a2 a3)))
  (.and (.imp a0 (.and (.neg a1) (.dia a1)))
  (.and (.imp a1 (.and (.neg a2) (.dia a2)))
  (.and (.imp a2 (.and (.neg a3) (.dia a3)))
  (.imp (.or a1 (.or a2 a3)) (.and (.ex a1) (.box (.all (.neg a0))))))))

/-- The formula `¬(a0 ∧ □∀D)`. -/
def J : Fml := .neg (.and a0 (.box (.all D)))

/-- The formula `J` is valid in all new frames. -/
theorem valid_J (F : Frame) : Valid (ins F) J := by
  rintro V x ⟨h0, hD⟩
  -- `Vis z`: the point `z` belongs to a world that `x` sees.
  let Vis : (ins F).W → Prop := fun z => ∃ u, (ins F).R x u ∧ (ins F).E u z
  have hD : ∀ z, Vis z → Sat (ins F) V D z := fun z ⟨u, hu, hz⟩ => hD u hu z hz
  have visR : ∀ {z y}, Vis z → (ins F).R z y → Vis y := fun ⟨u, hu, hz⟩ hy => by
    obtain ⟨u', hu', h⟩ := (ins F).comm hz hy
    exact ⟨u', (ins F).trans hu hu', h⟩
  have visE : ∀ {z y}, Vis z → (ins F).E z y → Vis y := fun ⟨u, hu, hz⟩ hy => ⟨u, hu, (ins F).etrans hz hy⟩
  have s1 : ∀ {z}, Vis z → V 0 z → ¬ V 1 z ∧ ∃ y, (ins F).R z y ∧ V 1 y := fun {z} hz h =>
    ⟨((hD z hz).2.1 h).1, sat_dia.1 ((hD z hz).2.1 h).2⟩
  have s2 : ∀ {z}, Vis z → V 1 z → ¬ V 2 z ∧ ∃ y, (ins F).R z y ∧ V 2 y := fun {z} hz h =>
    ⟨((hD z hz).2.2.1 h).1, sat_dia.1 ((hD z hz).2.2.1 h).2⟩
  have s3 : ∀ {z}, Vis z → V 2 z → ¬ V 3 z ∧ ∃ y, (ins F).R z y ∧ V 3 y := fun {z} hz h =>
    ⟨((hD z hz).2.2.2.1 h).1, sat_dia.1 ((hD z hz).2.2.2.1 h).2⟩
  have s4 : ∀ {z}, Vis z → ¬ V 0 z → (∃ y, (ins F).E z y ∧ V 1 y) ∧
      ∀ u, (ins F).R z u → ∀ y, (ins F).E u y → ¬ V 0 y := fun {z} hz h => by
    have := (hD z hz).2.2.2.2 ((hD z hz).1.resolve_left h)
    exact ⟨sat_ex.1 this.1, this.2⟩
  -- A maximal old point has type `3`.
  have max3 : ∀ {m : F.W}, Vis (.inl m) → (∀ z, F.R m z → z = m) → (∀ u, Cp F u → ¬ F.R m u ∨ F.E m u) →
      ¬ V 0 (.inl m) ∧ ¬ V 1 (.inl m) ∧ ¬ V 2 (.inl m) := by
    intro m hm hmax hu
    have only : ∀ y, (ins F).R (.inl m) y → y = .inl m := by
      intro y hy
      cases y with
      | inl y => exact congrArg _ (hmax y hy)
      | inr u => exact ((hu u.1 u.2).elim (fun h => h hy.1) hy.2).elim
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · obtain ⟨h', y, hy, h1⟩ := s1 hm h; exact h' (only y hy ▸ h1)
    · obtain ⟨h', y, hy, h1⟩ := s2 hm h; exact h' (only y hy ▸ h1)
    · obtain ⟨h', y, hy, h1⟩ := s3 hm h; exact h' (only y hy ▸ h1)
  have copy3 : ∀ m : {m // Cp F m}, Vis (.inl m.1) → ¬ V 0 (.inl m.1) ∧ ¬ V 1 (.inl m.1) ∧ ¬ V 2 (.inl m.1) :=
    fun m hm => max3 hm m.2.1 fun u _ => Classical.or_iff_not_imp_left.2 fun h => by
      have := m.2.1 u (Classical.not_not.1 h); exact this ▸ F.erefl _
  -- What a copy sees.
  have see : ∀ (m : {m // Cp F m}) y, (ins F).R (.inr m) y → y = .inr m ∨ y = .inl m.1 := by
    intro m y hy
    cases y with
    | inl y => exact .inr (congrArg _ hy)
    | inr n => exact .inl (congrArg _ (Eq.symm hy))
  -- A copy has neither the type `0` nor the type `1`.
  have copy0 : ∀ m : {m // Cp F m}, Vis (.inr m) → ¬ V 0 (.inr m) := by
    intro m hm h
    obtain ⟨h', y, hy, h1⟩ := s1 hm h
    rcases see m y hy with rfl | rfl
    · exact h' h1
    · exact (copy3 m (visR hm hy)).2.1 h1
  have copy1 : ∀ m : {m // Cp F m}, Vis (.inr m) → ¬ V 1 (.inr m) := by
    intro m hm h
    obtain ⟨h', y, hy, h1⟩ := s2 hm h
    rcases see m y hy with rfl | rfl
    · exact h' h1
    · exact (copy3 m (visR hm hy)).2.2 h1
  -- So no copy is visible.
  have no_copy : ∀ m : {m // Cp F m}, ¬ Vis (.inr m) := by
    intro m hm
    obtain ⟨⟨y, hy, h1⟩, _⟩ := s4 hm (copy0 m hm)
    cases y with
    | inl y => exact hy
    | inr n => exact copy1 n (visE hm hy) h1
  have visx : Vis x := ⟨x, (ins F).refl x, (ins F).erefl x⟩
  cases x with
  | inr m => exact no_copy m visx
  | inl x =>
    -- Go to a point of type `1`, and from there to a final world.
    obtain ⟨_, u, hu, h1⟩ := s1 visx h0
    cases u with
    | inr m => exact no_copy m (visR visx hu)
    | inl u =>
      have visu : Vis (.inl u) := visR visx hu
      have hu0 : ¬ V 0 (.inl u) := fun h => (s1 visu h).1 h1
      obtain ⟨k, hk, hfin⟩ := exists_final u
      have visk : Vis (.inl k) := visR (y := .inl k) visu hk
      have hk0 := (s4 visu hu0).2 (.inl k) hk
      -- The point `x` does not belong to the final world.
      have hxk : ¬ F.E x k := fun h => hk0 (.inl x) (F.esymm h) h0
      -- The final world has a point that is not maximal.
      obtain ⟨⟨y, hy, hy1⟩, _⟩ := s4 visk (hk0 (.inl k) (F.erefl k))
      cases y with
      | inr m => exact hy
      | inl y =>
        obtain ⟨hy2, z, hz, hz2⟩ := s2 (visE visk hy) hy1
        cases z with
        | inr m => exact no_copy m (visR (visE visk hy) hz)
        | inl z =>
          have hne : z ≠ y := fun e => hy2 (e ▸ hz2)
          -- So its maximal points have copies, and `x` sees one of them.
          obtain ⟨m, hm, hmax⟩ := exists_max k
          have hmk : F.E m k := hfin k m (F.erefl k) hm
          have hc : Cp F m := ⟨hmax, fun a b ha hb => F.etrans (hfin a b (F.etrans ha hmk) hb) (F.esymm hmk),
            y, z, F.etrans (F.esymm hy) (F.esymm hmk), hz, hne⟩
          exact no_copy ⟨m, hc⟩ (visR (y := .inr ⟨m, hc⟩) visx
            ⟨F.trans hu (F.trans hk hm), fun h => hxk (F.etrans h hmk)⟩)

/-! ## A frame that refutes `J` -/

/-- One world with a single point `0`, and above it a world with the points `1 < 2 < 3`. -/
def G3 : Frame where
  W := Fin 4
  R x y := x ≤ y
  E x y := (x = 0 ↔ y = 0)
  refl := by decide
  trans {x y z} := by revert x y z; decide
  antisymm {x y} := by revert x y; decide
  erefl := by decide
  esymm {x y} := by revert x y; decide
  etrans {x y z} := by revert x y z; decide
  comm {x y z} := by revert x y z; decide
  points := [0, 1, 2, 3]
  mem_points := by decide

theorem not_valid_J : ¬ Valid G3 J := by
  intro h
  refine h (fun p x => p = x.val) (0 : Fin 4) ⟨rfl, ?_⟩
  intro (_ : Fin 4) _ (z : Fin 4) _
  have hz : z.val < 4 := z.isLt
  refine ⟨?_, fun (h : 0 = z.val) => ⟨?_, sat_dia.2 ⟨(1 : Fin 4), ?_, rfl⟩⟩,
    fun (h : 1 = z.val) => ⟨?_, sat_dia.2 ⟨(2 : Fin 4), ?_, rfl⟩⟩,
    fun (h : 2 = z.val) => ⟨?_, sat_dia.2 ⟨(3 : Fin 4), ?_, rfl⟩⟩,
    fun (h : 1 = z.val ∨ 2 = z.val ∨ 3 = z.val) => ⟨sat_ex.2 ⟨(1 : Fin 4), ?_, rfl⟩, ?_⟩⟩
  · show 0 = z.val ∨ 1 = z.val ∨ 2 = z.val ∨ 3 = z.val
    omega
  · show ¬ 1 = z.val
    omega
  · show z.val ≤ 1
    omega
  · show ¬ 2 = z.val
    omega
  · show z.val ≤ 2
    omega
  · show ¬ 3 = z.val
    omega
  · show z.val ≤ 3
    omega
  · show z = 0 ↔ (1 : Fin 4) = 0
    exact ⟨fun e => by subst e; simp at h, fun e => absurd e (by decide)⟩
  · intro (u : Fin 4) (hu : z.val ≤ u.val) (y : Fin 4) (hy : u = 0 ↔ y = 0) (h0 : 0 = y.val)
    have : u = 0 := hy.2 (Fin.ext h0.symm)
    subst this
    have : z.val ≤ 0 := hu
    omega

/-! ## The two logics -/

/-- The logic of all finite partially ordered frames. By the finite model property this is the
logic `MGrz`. -/
def L0 (a : Fml) : Prop := ∀ F, Valid F a

/-- The logic of the new frames. -/
def L1 (a : Fml) : Prop := ∀ F, Valid (ins F) a

/-- `L1` is closed under the rules of a modal logic. -/
theorem L1_mp {a b : Fml} (h1 : L1 (.imp a b)) (h2 : L1 a) : L1 b := fun F V x => h1 F V x (h2 F V x)
theorem L1_box {a : Fml} (h : L1 a) : L1 (.box a) := fun F _ _ y _ => h F _ y
theorem L1_all {a : Fml} (h : L1 a) : L1 (.all a) := fun F _ _ y _ => h F _ y
theorem L1_subst {a : Fml} (h : L1 a) (f : Nat → Fml) : L1 (a.subst f) :=
  fun F _ x => (sat_subst f a x).2 (h F _ x)

/-- Grzegorczyk's axiom is valid in all finite partially ordered frames. -/
theorem L0_grz (a : Fml) : L0 (.imp (.box (.imp (.box (.imp a (.box a))) a)) a) := by
  intro F V x
  refine up_induction (P := fun x => Sat F V (.imp (.box (.imp (.box (.imp a (.box a))) a)) a) x) (fun x ih => ?_) x
  intro h
  refine Classical.byContradiction fun hn => hn (h x (F.refl x) fun y hy ha => ?_)
  -- Above `x` the formula is true everywhere.
  have hy' : y ≠ x := fun e => hn (e ▸ ha)
  intro z hz
  have hz' : z ≠ x := fun e => hy' (F.antisymm (e ▸ hz) hy)
  exact ih z (F.trans hy hz) hz' fun u hu => h u (F.trans (F.trans hy hz) hu)

/-- **Theorem 8.** The logic `L1` is a proper extension of `L0`, and both logics contain the same
translations of intuitionistic formulas. -/
theorem theorem8 : (∀ a, L0 a → L1 a) ∧ (L1 J ∧ ¬ L0 J) ∧ ∀ a : IFml, L0 (T a) ↔ L1 (T a) :=
  ⟨fun _ h F => h (ins F), ⟨valid_J, fun h => not_valid_J (h G3)⟩, fun a =>
    ⟨fun h F => h (ins F), fun h F _ x => (sat_ins a (.inl x)).1 (h F _ (.inl x))⟩⟩

end Monadic
