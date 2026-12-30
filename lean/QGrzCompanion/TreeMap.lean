import QGrzCompanion.TreeFormula

/-!
# Mapping maximal consistent sets onto a tree

Suppose that a maximal consistent set `u` contains the translated hypotheses of a tree `F`, and
says that we are in the root cluster. Then the sets above `u` can be mapped onto the points of
`F`. The map respects the order in both directions, and sentences describe it. So a
propositional formula that fails in `F` has a substitution instance outside some set above `u`.
-/

namespace QGrzCompanion

open Forest

variable {Ax : MFml → Prop}

/-- Maximal consistent sets for the calculus with the additional axioms `Ax`. -/
abbrev Mc (Ax : MFml → Prop) := (calcQ Ax).Mcs

open Calc.Mcs (Le)

namespace Calc.Mcs

variable (u : Mc Ax)

theorem Timp {a b : IFml} (h : u.S (T (.imp a b))) (ha : u.S (T a)) : u.S (T b) :=
  u.mp (Le.refl u _ h) ha

theorem Tup {u v : Mc Ax} (h : Le u v) {a : IFml} (ha : u.S (T a)) : v.S (T a) :=
  h _ (u.mp (u.thm (Der.persist a).closed) ha)

theorem Timp_ex {a b : IFml} (h : ¬ u.S (T (.imp a b))) : ∃ v, Le u v ∧ v.S (T a) ∧ ¬ v.S (T b) := by
  refine Classical.byContradiction fun hn => h ((u.box).2 fun v hv => (v.imp).2 fun ha => ?_)
  exact Classical.byContradiction fun hb => hn ⟨v, hv, ha, hb⟩

/-! ## The points of a cluster -/

/-- Some `x` indicates the point `j`. -/
abbrev A (o j : Nat) : MFml := .ex (.and (T (lp o j 0)) (.neg (T (lq o 0))))

/-- Some `x` indicates a point below `j`. -/
abbrev Alt (o j : Nat) : MFml := .ex (.and (T (ps o j 0)) (.neg (T (lq o 0))))

theorem Alt_iff (o : Nat) : ∀ n, u.S (Alt o n) ↔ ∃ j, j < n ∧ u.S (A o j)
  | 0 => by
      refine ⟨fun h => (u.cons (u.mp (u.thm ?_) h)).elim, fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)⟩
      exact Der.closed (.intro (.exE (b := .bot) (.hyp (.head _)) (.andL (.hyp (.head _)))))
  | n + 1 => by
      constructor
      · intro h
        have h1 : MPrf Ax (.imp (Alt o (n + 1)) (.or (Alt o n) (A o n))) :=
          ex_or (S := fun i => T (ps o n i)) (P := fun i => T (lp o n i)) (Q := fun i => T (lq o i))
        rcases (u.or).1 (u.mp (u.thm h1) h) with h | h
        · obtain ⟨j, hj, h⟩ := (Alt_iff o n).1 h
          exact ⟨j, Nat.lt_succ_of_lt hj, h⟩
        · exact ⟨n, Nat.lt_succ_self n, h⟩
      · rintro ⟨j, hj, h⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · refine u.mp (u.thm (ex_mono (Der.closed (.intro ?_)))) ((Alt_iff o n).2 ⟨j, hj, h⟩)
          exact .andI (.orL (.andL (b := .neg (T (lq o 0))) (.hyp (.head _))))
            (.andR (a := T (ps o n 0)) (.hyp (.head _)))
        · refine u.mp (u.thm (ex_mono (Der.closed (.intro ?_)))) h
          exact .andI (.orR (.andL (b := .neg (T (lq o 0))) (.hyp (.head _))))
            (.andR (a := T (lp o j 0)) (.hyp (.head _)))

/-- We are at the point `j`: this is the least point that is indicated, and `0` if there is
none. -/
def At (o m : Nat) (j : Nat) : Prop :=
  (j = 0 ∧ ∀ i, i ≤ m → ¬ u.S (A o i)) ∨ (u.S (A o j) ∧ ∀ i, i < j → ¬ u.S (A o i))

/-- A sentence that says that we are at the point `j`. -/
def pt (o m : Nat) : Nat → MFml
  | 0 => .or (A o 0) (.neg (Alt o (m + 1)))
  | j + 1 => .and (A o (j + 1)) (.neg (Alt o (j + 1)))

theorem not_iff {a : MFml} : u.S (.neg a) ↔ ¬ u.S a :=
  (u.imp).trans ⟨fun h ha => u.cons (h ha), fun h ha => (h ha).elim⟩

theorem pt_iff (o m : Nat) : ∀ j, u.S (pt o m j) ↔ u.At o m j
  | 0 => by
      refine (u.or).trans ?_
      rw [u.not_iff, Alt_iff]
      constructor
      · rintro (h | h)
        · exact .inr ⟨h, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
        · exact .inl ⟨rfl, fun i hi h' => h ⟨i, Nat.lt_succ_of_le hi, h'⟩⟩
      · rintro (⟨_, h⟩ | ⟨h, _⟩)
        · exact .inr fun ⟨i, hi, h'⟩ => h i (Nat.le_of_lt_succ hi) h'
        · exact .inl h
  | j + 1 => by
      refine (u.and).trans ?_
      rw [u.not_iff, Alt_iff]
      constructor
      · exact fun ⟨h1, h2⟩ => .inr ⟨h1, fun i hi h => h2 ⟨i, hi, h⟩⟩
      · rintro (⟨h, _⟩ | ⟨h1, h2⟩)
        · exact absurd h (Nat.succ_ne_zero _)
        · exact ⟨h1, fun ⟨i, hi, h⟩ => h2 i hi h⟩

theorem least {P : Nat → Prop} : ∀ n, P n → ∃ m, m ≤ n ∧ P m ∧ ∀ i, i < m → ¬ P i := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    by_cases h : ∃ i, i < n ∧ P i
    · obtain ⟨i, hi, h⟩ := h
      obtain ⟨m, hm, h'⟩ := ih i hi h
      exact ⟨m, by omega, h'⟩
    · exact ⟨n, Nat.le_refl n, hn, fun i hi h' => h ⟨i, hi, h'⟩⟩

theorem exists_at (o m : Nat) : ∃ j, j ≤ m ∧ u.At o m j := by
  by_cases h : ∃ i, i ≤ m ∧ u.S (A o i)
  · obtain ⟨i, hi, h⟩ := h
    obtain ⟨j, hj, h1, h2⟩ := least (P := fun i => u.S (A o i)) i h
    exact ⟨j, Nat.le_trans hj hi, .inr ⟨h1, h2⟩⟩
  · exact ⟨0, Nat.zero_le _, .inl ⟨rfl, fun i hi h' => h ⟨i, hi, h'⟩⟩⟩

theorem at_unique {o m i j : Nat} (hi : i ≤ m) (hj : j ≤ m) (h1 : u.At o m i) (h2 : u.At o m j) :
    i = j := by
  rcases h1 with ⟨rfl, h1⟩ | ⟨h1, h1'⟩ <;> rcases h2 with ⟨rfl, h2⟩ | ⟨h2, h2'⟩
  · rfl
  · exact absurd h2 (h1 j hj)
  · exact absurd h1 (h2 i hi)
  · rcases Nat.lt_trichotomy i j with h | h | h
    · exact absurd h1 (h2' i h)
    · exact h
    · exact absurd h2 (h1' j h)

/-- The formula `E o j g → g` does its work: we can reach the point `j` without `g`. -/
theorem reach_at {o m j : Nat} {g : IFml} (hc : ∀ f, g.ren f = g) (hE : u.S (T (.imp (E o j g) g)))
    (hg : ¬ u.S (T g)) : ∃ v, Le u v ∧ v.At o m j ∧ ¬ v.S (T g) := by
  refine Classical.byContradiction fun hn => hg (u.Timp hE ?_)
  have h1 : u.S (.box (.imp (.and (A o j) (.neg (Alt o j))) (T g))) :=
    (u.box).2 fun v hv => (v.imp).2 fun h => Classical.byContradiction fun hg' => hn <| by
      have h := (v.and).1 h
      refine ⟨v, hv, .inr ⟨h.1, fun i hi h' => ?_⟩, hg'⟩
      exact (v.not_iff).1 h.2 ((v.Alt_iff o j).2 ⟨i, hi, h'⟩)
  have h2 : Der Ax [.box (.imp (.and (A o j) (.neg (Alt o j))) (T g))] (T (E o j g)) :=
    E_of (P := fun i => T (lp o j i)) (Q := fun i => T (lq o i)) (S := fun i => T (ps o j i)) (c := T g)
      (fun i f => by rw [← T_ren, lp_ren]) (fun _ _ => rfl) (fun i f => by rw [← T_ren, ps_ren])
      (fun f => by rw [← T_ren, hc])
  exact u.mp (u.thm h2.intro.closed) h1

/-! ## The map onto the forest -/

/-- The set `u` is mapped to the given point of the forest. -/
def Pos : {F : Forest} → Nat → Pt F → Mc Ax → Prop
  | .cons m _ k _, o, .here j _, u => u.S (T (lr o)) ∧ ¬ u.S (T (top k (o + 1))) ∧ u.At o m j
  | .cons _ _ _ _, o, .kid x, u => u.S (T (lr o)) ∧ Pos (o + 1) x u
  | .cons _ _ k _, o, .sib x, u => ¬ u.S (T (lr o)) ∧ Pos (o + 1 + size k) x u

/-- The set `u` contains the translations of all formulas of the list. -/
def Has (u : Mc Ax) (L : List IFml) : Prop := ∀ a, a ∈ L → u.S (T a)

theorem Has.up {u v : Mc Ax} (h : Le u v) {L : List IFml} (hu : Has u L) : Has v L :=
  fun a ha => Tup h (hu a ha)

theorem Has.append {u : Mc Ax} {L L' : List IFml} (h : Has u (L ++ L')) : Has u L ∧ Has u L' :=
  ⟨fun a ha => h a (List.mem_append_left _ ha), fun a ha => h a (List.mem_append_right _ ha)⟩

theorem Has.cons {u : Mc Ax} {a : IFml} {L : List IFml} (h : Has u (a :: L)) : u.S (T a) ∧ Has u L :=
  ⟨h a (.head _), fun b hb => h b (.tail _ hb)⟩

/-- The parts of the hypotheses. -/
theorem Has.parts {u : Mc Ax} {m : Nat} {v : Nat → Nat → Prop} {k s : Forest} {o : Nat}
    (h : Has u (hyps (.cons m v k s) o)) :
    u.S (T (.imp (lr o) (.neg (top s (o + 1 + size k))))) ∧ Has u (clus m o (top k (o + 1))) ∧
      Has u (entry k (lr o) (top k (o + 1)) (o + 1)) ∧ Has u (hyps k (o + 1)) ∧
      Has u (hyps s (o + 1 + size k)) := by
  obtain ⟨h1, h⟩ := h.cons
  obtain ⟨h2, h⟩ := h.append
  obtain ⟨h3, h⟩ := h.append
  exact ⟨h1, h2, h3, h.append⟩

theorem top_of_pos : ∀ {F : Forest} {o : Nat} {x : Pt F} {u : Mc Ax}, Pos o x u → u.S (T (top F o))
  | _, _, .here _ _, u, h => (u.or).2 (.inl h.1)
  | _, _, .kid _, u, h => (u.or).2 (.inl h.1)
  | _, _, .sib _, u, h => (u.or).2 (.inr (top_of_pos h.2))

/-- Every set that says that we are in the forest is mapped to some point. -/
theorem exists_pos : ∀ (F : Forest) (o : Nat) (u : Mc Ax), u.S (T (top F o)) → ∃ x : Pt F, Pos o x u
  | .nil, _, u, h => (u.cons h).elim
  | .cons m v k s, o, u, h => by
      by_cases hr : u.S (T (lr o))
      · by_cases hk : u.S (T (top k (o + 1)))
        · obtain ⟨x, hx⟩ := exists_pos k _ u hk
          exact ⟨.kid x, hr, hx⟩
        · obtain ⟨j, hj, h⟩ := u.exists_at o m
          exact ⟨.here j hj, hr, hk, h⟩
      · obtain ⟨x, hx⟩ := exists_pos s _ u (((u.or).1 h).resolve_left hr)
        exact ⟨.sib x, hr, hx⟩

/-- The trees of a forest exclude each other. -/
theorem excl {u : Mc Ax} {m : Nat} {v : Nat → Nat → Prop} {k s : Forest} {o : Nat}
    (h : Has u (hyps (.cons m v k s) o)) (hs : u.S (T (top s (o + 1 + size k)))) : ¬ u.S (T (lr o)) :=
  fun hr => u.cons (u.Timp (a := top s (o + 1 + size k)) (b := .bot) (u.Timp h.parts.1 hr) hs)

/-- The map is monotone. -/
theorem pos_up : ∀ {F : Forest} {o : Nat} {x : Pt F} {u v : Mc Ax}, Has u (hyps F o) → Pos o x u →
    Le u v → ∃ y, R x y ∧ Pos o y v
  | .cons m _ k _, o, .here j hj, u, v, _, hx, huv => by
      have hr := Tup huv hx.1
      by_cases hk : v.S (T (top k (o + 1)))
      · obtain ⟨y, hy⟩ := exists_pos k _ v hk
        exact ⟨.kid y, .up y, hr, hy⟩
      · obtain ⟨i, hi, h⟩ := v.exists_at o m
        exact ⟨.here i hi, .here, hr, hk, h⟩
  | .cons _ _ _ _, _, .kid x, u, v, h, hx, huv => by
      obtain ⟨y, hxy, hy⟩ := pos_up h.parts.2.2.2.1 hx.2 huv
      exact ⟨.kid y, .kid hxy, Tup huv hx.1, hy⟩
  | .cons _ _ _ _, _, .sib x, u, v, h, hx, huv => by
      obtain ⟨y, hxy, hy⟩ := pos_up h.parts.2.2.2.2 hx.2 huv
      exact ⟨.sib y, .sib hxy, excl (h.up huv) (top_of_pos hy), hy⟩

/-- From a set in a root cluster we can reach every point of this cluster. -/
theorem reach_here {u : Mc Ax} {m : Nat} {v : Nat → Nat → Prop} {k s : Forest} {o : Nat}
    (h : Has u (hyps (.cons m v k s) o)) (hr : u.S (T (lr o))) (hk : ¬ u.S (T (top k (o + 1))))
    (j : Nat) (hj : j ≤ m) : ∃ w, Le u w ∧ Pos o (.here j hj : Pt (.cons m v k s)) w := by
  have hE := u.Timp (h.parts.2.1 _ (List.mem_map.2 ⟨j, List.mem_range.2 (Nat.lt_succ_of_le hj), rfl⟩)) hr
  obtain ⟨w, hw, h1, h2⟩ := u.reach_at (m := m) (fun f => top_ren f k _) hE hk
  exact ⟨w, hw, Tup hw hr, h2, h1⟩

/-- As long as `c` holds and `g` does not, we can reach every point of the forest. -/
theorem reach : ∀ {F : Forest} {o : Nat} {c g : IFml} {u : Mc Ax}, Has u (entry F c g o) →
    Has u (hyps F o) → u.S (T c) → ¬ u.S (T g) → ∀ y : Pt F, ∃ v, Le u v ∧ Pos o y v
  | .cons m _ k _, o, c, g, u, he, h, hc, hg, y => by
      obtain ⟨he1, he2⟩ := he.cons
      -- First we enter the root cluster of the first tree.
      obtain ⟨v, huv, hr, hk⟩ := u.Timp_ex fun h' => hg (u.Timp (u.Timp he1 hc) h')
      have hv := h.up huv
      cases y with
      | here j hj =>
        obtain ⟨w, hw, h1⟩ := reach_here hv hr hk j hj
        exact ⟨w, huv.trans hw, h1⟩
      | kid y =>
        obtain ⟨w, hw, h1⟩ := reach hv.parts.2.2.1 hv.parts.2.2.2.1 hr hk y
        exact ⟨w, huv.trans hw, Tup hw hr, h1⟩
      | sib y =>
        obtain ⟨w, hw, h1⟩ := reach he2 h.parts.2.2.2.2 hc hg y
        exact ⟨w, hw, excl (h.up hw) (top_of_pos h1), h1⟩

/-- The map is open. -/
theorem pos_back : ∀ {F : Forest} {o : Nat} {x y : Pt F} {u : Mc Ax}, Has u (hyps F o) → Pos o x u →
    R x y → ∃ v, Le u v ∧ Pos o y v
  | .cons _ _ _ _, _, .here _ _, .here j hj, _, h, hx, _ => reach_here h hx.1 hx.2.1 j hj
  | .cons _ _ _ _, _, .here _ _, .kid y, _, h, hx, _ => by
      obtain ⟨v, hv, h1⟩ := reach h.parts.2.2.1 h.parts.2.2.2.1 hx.1 hx.2.1 y
      exact ⟨v, hv, Tup hv hx.1, h1⟩
  | .cons _ _ _ _, _, .kid _, .kid _, _, h, hx, .kid hxy => by
      obtain ⟨v, hv, h1⟩ := pos_back h.parts.2.2.2.1 hx.2 hxy
      exact ⟨v, hv, Tup hv hx.1, h1⟩
  | .cons _ _ _ _, _, .sib _, .sib _, _, h, hx, .sib hxy => by
      obtain ⟨v, hv, h1⟩ := pos_back h.parts.2.2.2.2 hx.2 hxy
      exact ⟨v, hv, excl (h.up hv) (top_of_pos h1), h1⟩

/-! ## The substitution -/

open Classical in
/-- We are at a point below `n` where the letter `a` is true. -/
noncomputable def pick (o m : Nat) (v : Nat → Nat → Prop) (a : Nat) : Nat → MFml
  | 0 => .bot
  | n + 1 => .or (pick o m v a n) (if v n a then pt o m n else .bot)

theorem pick_iff (o m : Nat) (v : Nat → Nat → Prop) (a : Nat) : ∀ n,
    u.S (pick o m v a n) ↔ ∃ j, j < n ∧ v j a ∧ u.At o m j
  | 0 => ⟨fun h => (u.cons h).elim, fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
      refine (u.or).trans ?_
      rw [pick_iff o m v a n]
      constructor
      · rintro (⟨j, hj, h⟩ | h)
        · exact ⟨j, Nat.lt_succ_of_lt hj, h⟩
        · by_cases hv : v n a
          · rw [ite_eq_left hv] at h
            exact ⟨n, Nat.lt_succ_self n, hv, (u.pt_iff o m n).1 h⟩
          · rw [ite_eq_right hv] at h
            exact (u.cons h).elim
      · rintro ⟨j, hj, hv, h⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact .inl ⟨j, hj, hv, h⟩
        · refine .inr ?_
          rw [ite_eq_left hv]
          exact (u.pt_iff o m j).2 h

/-- The sentence that is put for the letter `a`: it says that we are at a point of the forest
where `a` is true. -/
noncomputable def letter : Forest → Nat → Nat → MFml
  | .nil, _, _ => .bot
  | .cons m v k s, o, a =>
      .or (.and (T (lr o)) (.or (.and (T (top k (o + 1))) (letter k (o + 1) a))
        (.and (.neg (T (top k (o + 1)))) (pick o m v a (m + 1)))))
        (.and (.neg (T (lr o))) (letter s (o + 1 + size k) a))

theorem letter_iff : ∀ {F : Forest} {o : Nat} {x : Pt F} {u : Mc Ax} (a : Nat), Pos o x u →
    (u.S (letter F o a) ↔ Forest.val x a)
  | .cons m v k s, o, .here j hj, u, a, ⟨h1, h2, h3⟩ => by
      refine (u.or).trans ?_
      refine (or_congr ((u.and).trans (and_congr Iff.rfl ((u.or).trans (or_congr (u.and) (u.and))))) (u.and)).trans ?_
      rw [u.not_iff, u.not_iff, pick_iff]
      constructor
      · rintro (⟨_, ⟨h, _⟩ | ⟨_, i, hi, hv, h⟩⟩ | ⟨h, _⟩)
        · exact absurd h h2
        · exact u.at_unique (Nat.le_of_lt_succ hi) hj h h3 ▸ hv
        · exact absurd h1 h
      · exact fun h => .inl ⟨h1, .inr ⟨h2, j, Nat.lt_succ_of_le hj, h, h3⟩⟩
  | .cons m v k s, o, .kid x, u, a, ⟨h1, h2⟩ => by
      refine Iff.trans ?_ (letter_iff (x := x) a h2)
      refine (u.or).trans ?_
      refine (or_congr ((u.and).trans (and_congr Iff.rfl ((u.or).trans (or_congr (u.and) (u.and))))) (u.and)).trans ?_
      rw [u.not_iff, u.not_iff]
      constructor
      · rintro (⟨_, ⟨_, h⟩ | ⟨h, _⟩⟩ | ⟨h, _⟩)
        · exact h
        · exact absurd (top_of_pos h2) h
        · exact absurd h1 h
      · exact fun h => .inl ⟨h1, .inl ⟨top_of_pos h2, h⟩⟩
  | .cons m v k s, o, .sib x, u, a, ⟨h1, h2⟩ => by
      refine Iff.trans ?_ (letter_iff (x := x) a h2)
      refine (u.or).trans ((or_congr (u.and) (u.and)).trans ?_)
      rw [u.not_iff]
      constructor
      · rintro (⟨h, _⟩ | ⟨_, h⟩)
        · exact absurd h h1
        · exact h
      · exact fun h => .inr ⟨h1, h⟩

end Calc.Mcs

/-- Put modal predicate formulas for the letters of a propositional formula. -/
def PFml.subst (f : Nat → MFml) : PFml → MFml
  | .atom a => f a
  | .bot => .bot
  | .and a b => .and (a.subst f) (b.subst f)
  | .or a b => .or (a.subst f) (b.subst f)
  | .imp a b => .imp (a.subst f) (b.subst f)
  | .box a => .box (a.subst f)

open Calc.Mcs

/-- A set that is mapped to the point `x` contains exactly those substitution instances whose
propositional formulas are true at `x`. -/
theorem subst_iff {F : Forest} {o : Nat} : ∀ (a : PFml) {x : Pt F} {u : Mc Ax}, Has u (hyps F o) →
    Pos o x u → (u.S (a.subst (letter F o)) ↔ Forest.Sat x a)
  | .atom a, _, _, _, hx => letter_iff a hx
  | .bot, _, u, _, _ => ⟨fun h => (u.cons h).elim, fun h => h.elim⟩
  | .and a b, _, u, h, hx => (u.and).trans (and_congr (subst_iff a h hx) (subst_iff b h hx))
  | .or a b, _, u, h, hx => (u.or).trans (or_congr (subst_iff a h hx) (subst_iff b h hx))
  | .imp a b, _, u, h, hx => (u.imp).trans (imp_congr (subst_iff a h hx) (subst_iff b h hx))
  | .box a, x, u, h, hx => by
      refine (u.box).trans ⟨fun H y hxy => ?_, fun H v huv => ?_⟩
      · obtain ⟨v, huv, hy⟩ := pos_back h hx hxy
        exact (subst_iff a (h.up huv) hy).1 (H v huv)
      · obtain ⟨y, hxy, hy⟩ := pos_up h hx huv
        exact (subst_iff a (h.up huv) hy).2 (H y hxy)

/-- Let `a` be a propositional formula that fails at a root point of a finite tree. If a logic
above `QS4` proves all substitution instances of `a`, then it proves the translation of the
formula of this tree. -/
theorem T_treeFml_of_instances {a : PFml} (hAx : ∀ f, MPrf Ax (a.subst f)) {m : Nat}
    {v : Nat → Nat → Prop} {k : Forest} {j : Nat} {hj : j ≤ m}
    (h : ¬ Forest.Sat (.here j hj : Pt (.cons m v k .nil)) a) : MPrf Ax (T (treeFml m v k)) := by
  refine (calcQ Ax).prf_of_mcs fun u => Classical.byContradiction fun hu => ?_
  -- Some set above `u` contains all hypotheses, but not the conclusion.
  have H : ∀ (L : List IFml) (c : IFml) (u : Mc Ax), ¬ u.S (T (L.foldr .imp c)) →
      ∃ w : Mc Ax, Le u w ∧ Has w L ∧ ¬ w.S (T c) := by
    intro L c
    induction L with
    | nil => exact fun u hu => ⟨u, Le.refl u, fun _ h => (nomatch h), hu⟩
    | cons b L ih =>
      intro u hu
      obtain ⟨w, huw, hb, hw⟩ := u.Timp_ex hu
      obtain ⟨w', hww', hL, hc⟩ := ih w hw
      refine ⟨w', huw.trans hww', fun x hx => ?_, hc⟩
      cases hx with
      | head => exact Tup hww' hb
      | tail _ hx => exact hL x hx
  obtain ⟨w, _, hw, hc⟩ := H _ _ u hu
  -- Go to the root cluster, and there to the point where `a` fails.
  obtain ⟨w1, h1, hr, hk⟩ := w.Timp_ex hc
  obtain ⟨w2, h2, hx⟩ := reach_here (hw.up h1) hr hk j hj
  exact h ((subst_iff a ((hw.up h1).up h2) hx).1 (w2.thm (hAx _)))

end QGrzCompanion
