import QGrzCompanion.Theory

/-!
# Propositional `S4` and finite trees of clusters

Every formula that `S4` does not prove fails in a finite tree whose nodes are clusters
(`exists_forest`). This is a version of the well-known finite model property of `S4`.
-/

namespace QGrzCompanion

/-- Propositional modal formulas. -/
inductive PFml where
  | atom (p : Nat)
  | bot
  | and (a b : PFml)
  | or (a b : PFml)
  | imp (a b : PFml)
  | box (a : PFml)

/-- The propositional modal logic `S4`. -/
inductive S4 : PFml → Prop
  | k (a b) : S4 (.imp a (.imp b a))
  | s (a b c) : S4 (.imp (.imp a (.imp b c)) (.imp (.imp a b) (.imp a c)))
  | andI (a b) : S4 (.imp a (.imp b (.and a b)))
  | andL (a b) : S4 (.imp (.and a b) a)
  | andR (a b) : S4 (.imp (.and a b) b)
  | orL (a b) : S4 (.imp a (.or a b))
  | orR (a b) : S4 (.imp b (.or a b))
  | orE (a b c) : S4 (.imp (.imp a c) (.imp (.imp b c) (.imp (.or a b) c)))
  | dne (a) : S4 (.imp (.imp (.imp a .bot) .bot) a)
  | boxK (a b) : S4 (.imp (.box (.imp a b)) (.imp (.box a) (.box b)))
  | boxT (a) : S4 (.imp (.box a) a)
  | box4 (a) : S4 (.imp (.box a) (.box (.box a)))
  | mp {a b} : S4 (.imp a b) → S4 a → S4 b
  | nec {a} : S4 a → S4 (.box a)

namespace PFml

/-- Finite lists that together contain all formulas. -/
def stage : Nat → List PFml
  | 0 => [.bot]
  | n + 1 => stage n ++ (List.range n).map .atom
      ++ ((stage n).flatMap fun a => (stage n).flatMap fun b => [.and a b, .or a b, .imp a b])
      ++ (stage n).map .box

theorem stage_mono {n m : Nat} (h : n ≤ m) {a : PFml} (ha : a ∈ stage n) : a ∈ stage m := by
  induction h with
  | refl => exact ha
  | step _ ih => simp only [stage, List.mem_append]; exact .inl (.inl (.inl ih))

theorem mem_stage : ∀ a : PFml, ∃ n, a ∈ stage n
  | .atom p => ⟨p + 1 + 1, by
      simp only [stage, List.mem_append]
      exact .inl (.inl (.inr (List.mem_map.2 ⟨p, List.mem_range.2 (by omega), rfl⟩)))⟩
  | .bot => ⟨0, .head _⟩
  | .and a b => by
      obtain ⟨n, hn⟩ := mem_stage a; obtain ⟨m, hm⟩ := mem_stage b
      refine ⟨n + m + 1, ?_⟩
      simp only [stage, List.mem_append]
      exact .inl (.inr (List.mem_flatMap.2 ⟨a, stage_mono (by omega) hn,
        List.mem_flatMap.2 ⟨b, stage_mono (by omega) hm, by simp⟩⟩))
  | .or a b => by
      obtain ⟨n, hn⟩ := mem_stage a; obtain ⟨m, hm⟩ := mem_stage b
      refine ⟨n + m + 1, ?_⟩
      simp only [stage, List.mem_append]
      exact .inl (.inr (List.mem_flatMap.2 ⟨a, stage_mono (by omega) hn,
        List.mem_flatMap.2 ⟨b, stage_mono (by omega) hm, by simp⟩⟩))
  | .imp a b => by
      obtain ⟨n, hn⟩ := mem_stage a; obtain ⟨m, hm⟩ := mem_stage b
      refine ⟨n + m + 1, ?_⟩
      simp only [stage, List.mem_append]
      exact .inl (.inr (List.mem_flatMap.2 ⟨a, stage_mono (by omega) hn,
        List.mem_flatMap.2 ⟨b, stage_mono (by omega) hm, by simp⟩⟩))
  | .box a => by
      obtain ⟨n, hn⟩ := mem_stage a
      refine ⟨n + 1, ?_⟩
      simp only [stage, List.mem_append]
      exact .inr (List.mem_map.2 ⟨a, hn, rfl⟩)

/-- Subformulas. -/
def sub : PFml → List PFml
  | atom p => [atom p]
  | bot => [bot]
  | and a b => and a b :: (sub a ++ sub b)
  | or a b => or a b :: (sub a ++ sub b)
  | imp a b => imp a b :: (sub a ++ sub b)
  | box a => box a :: sub a

theorem mem_sub (a : PFml) : a ∈ sub a := by cases a <;> exact .head _

end PFml

/-- `S4` as a calculus. -/
def calcS4 : Calc PFml where
  bot := .bot
  and := .and
  or := .or
  imp := .imp
  box := .box
  Prf := S4
  k := .k
  s := .s
  andI := .andI
  andL := .andL
  andR := .andR
  orL := .orL
  orR := .orR
  orE := .orE
  dne := .dne
  boxK := .boxK
  boxT := .boxT
  box4 := .box4
  mp := .mp
  nec := .nec
  stage := PFml.stage
  mem_stage := PFml.mem_stage

/-! ## Forests of clusters -/

/-- Finite forests. The first tree of `cons m val kids sibs` has a root cluster with the points
`0, …, m`, where the letter `p` is true at the point `j` if `val j p` holds. Above the root
cluster are the trees of `kids`. The other trees of the forest are those of `sibs`. -/
inductive Forest where
  | nil
  | cons (m : Nat) (val : Nat → Nat → Prop) (kids sibs : Forest)

namespace Forest

/-- The points of a forest. -/
inductive Pt : Forest → Type
  | here {m val k s} (j : Nat) (h : j ≤ m) : Pt (cons m val k s)
  | kid {m val k s} : Pt k → Pt (cons m val k s)
  | sib {m val k s} : Pt s → Pt (cons m val k s)

/-- The order: a cluster sees itself and everything above it. -/
inductive R : {F : Forest} → Pt F → Pt F → Prop
  | here {m val k s i j hi hj} : R (.here (m := m) (val := val) (k := k) (s := s) i hi) (.here j hj)
  | up {m val k s i hi} (y : Pt k) : R (.here (m := m) (val := val) (k := k) (s := s) i hi) (.kid y)
  | kid {m val k s} {x y : Pt k} : R x y → R (.kid (m := m) (val := val) (s := s) x) (.kid y)
  | sib {m val k s} {x y : Pt s} : R x y → R (.sib (m := m) (val := val) (k := k) x) (.sib y)

/-- The letters that are true at a point. -/
def val : {F : Forest} → Pt F → Nat → Prop
  | cons _ v _ _, .here j _ => v j
  | cons _ _ _ _, .kid x => val x
  | cons _ _ _ _, .sib x => val x

theorem R.refl : ∀ {F : Forest} (x : Pt F), R x x
  | _, .here _ _ => .here
  | _, .kid x => .kid (R.refl x)
  | _, .sib x => .sib (R.refl x)

/-- Truth of a propositional modal formula at a point of a forest. -/
def Sat {F : Forest} : Pt F → PFml → Prop
  | x, .atom p => val x p
  | _, .bot => False
  | x, .and a b => Sat x a ∧ Sat x b
  | x, .or a b => Sat x a ∨ Sat x b
  | x, .imp a b => Sat x a → Sat x b
  | x, .box a => ∀ y, R x y → Sat y a

end Forest

open Forest

/-! ## The finite model property -/

section FMP

/-- A labelling of the points by maximal consistent sets that fits the formulas of `L`. -/
structure Fits (L : List PFml) (F : Forest) (lab : Pt F → calcS4.Mcs) : Prop where
  val : ∀ x p, val x p ↔ (lab x).S (.atom p)
  up : ∀ x y a, R x y → .box a ∈ L → (lab x).S (.box a) → (lab y).S (.box a)
  ex : ∀ x a, .box a ∈ L → ¬ (lab x).S (.box a) → ∃ y, R x y ∧ ¬ (lab y).S a

/-- In a fitting labelling truth and membership agree. -/
theorem Fits.truth {L : List PFml} {F : Forest} {lab : Pt F → calcS4.Mcs} (h : Fits L F lab) :
    ∀ (a : PFml), (∀ b, b ∈ a.sub → b ∈ L) → ∀ x, Sat x a ↔ (lab x).S a
  | .atom p, _, x => h.val x p
  | .bot, _, x => ⟨fun h => h.elim, fun h' => (lab x).cons h'⟩
  | .and a b, hL, x =>
      (and_congr (h.truth a (fun c hc => hL c (.tail _ (List.mem_append_left _ hc))) x)
        (h.truth b (fun c hc => hL c (.tail _ (List.mem_append_right _ hc))) x)).trans (lab x).and.symm
  | .or a b, hL, x =>
      (or_congr (h.truth a (fun c hc => hL c (.tail _ (List.mem_append_left _ hc))) x)
        (h.truth b (fun c hc => hL c (.tail _ (List.mem_append_right _ hc))) x)).trans (lab x).or.symm
  | .imp a b, hL, x =>
      (imp_congr (h.truth a (fun c hc => hL c (.tail _ (List.mem_append_left _ hc))) x)
        (h.truth b (fun c hc => hL c (.tail _ (List.mem_append_right _ hc))) x)).trans (lab x).imp.symm
  | .box a, hL, x => by
      have ih := h.truth a fun c hc => hL c (.tail _ hc)
      constructor
      · intro hx
        refine Classical.byContradiction fun hn => ?_
        obtain ⟨y, hy, hya⟩ := h.ex x a (hL _ (.head _)) hn
        exact hya ((ih y).1 (hx y hy))
      · intro hx y hy
        exact (ih y).2 ((lab y).mp ((lab y).thm (S4.boxT a)) (h.up x y a hy (hL _ (.head _)) hx))

/-- Finitely many maximal consistent sets represent all sets of a given kind, as far as the
formulas of `L` are concerned. -/
theorem exists_reps : ∀ (L : List PFml) (K : calcS4.Mcs → Prop), ∃ Ms : List calcS4.Mcs,
    (∀ M, M ∈ Ms → K M) ∧ ∀ M, K M → ∃ N, N ∈ Ms ∧ ∀ a, a ∈ L → (M.S a ↔ N.S a)
  | [], K => by
      by_cases h : ∃ M, K M
      · obtain ⟨M, hM⟩ := h
        exact ⟨[M], fun N hN => List.mem_singleton.1 hN ▸ hM, fun _ _ => ⟨M, .head _, fun _ h => nomatch h⟩⟩
      · exact ⟨[], fun _ h => (nomatch h), fun M hM => absurd ⟨M, hM⟩ h⟩
  | b :: L, K => by
      obtain ⟨Ms, h1, h2⟩ := exists_reps L fun M => K M ∧ M.S b
      obtain ⟨Ns, h3, h4⟩ := exists_reps L fun M => K M ∧ ¬ M.S b
      refine ⟨Ms ++ Ns, fun M hM => (List.mem_append.1 hM).elim (fun h => (h1 M h).1) fun h => (h3 M h).1,
        fun M hM => ?_⟩
      by_cases hb : M.S b
      · obtain ⟨N, hN, e⟩ := h2 M ⟨hM, hb⟩
        refine ⟨N, List.mem_append_left _ hN, fun a ha => ?_⟩
        cases ha with
        | head => exact ⟨fun _ => (h1 N hN).2, fun _ => hb⟩
        | tail _ ha => exact e a ha
      · obtain ⟨N, hN, e⟩ := h4 M ⟨hM, hb⟩
        refine ⟨N, List.mem_append_right _ hN, fun a ha => ?_⟩
        cases ha with
        | head => exact ⟨fun h => absurd h hb, fun h => absurd h (h3 N hN).2⟩
        | tail _ ha => exact e a ha

/-- The number of formulas of the list that do not belong to the set. -/
noncomputable def miss (L : List PFml) (M : calcS4.Mcs) : Nat := by
  classical exact (L.filter fun a => decide (¬ M.S a)).length

theorem miss_le {M N : calcS4.Mcs} : ∀ {L : List PFml}, (∀ a, a ∈ L → M.S a → N.S a) → miss L N ≤ miss L M
  | [], _ => Nat.le_refl _
  | b :: L, h => by
      have ih := miss_le (L := L) fun a ha => h a (.tail _ ha)
      have hb := h b (.head _)
      unfold miss at ih ⊢
      by_cases h1 : M.S b
      · simpa [List.filter_cons, h1, hb h1] using ih
      · by_cases h2 : N.S b
        · simp only [List.filter_cons, h1, h2, not_true, not_false_iff, decide_true, decide_false, ite_true, List.length_cons]
          exact Nat.le_succ_of_le ih
        · simpa [List.filter_cons, h1, h2] using ih

theorem miss_lt {M N : calcS4.Mcs} : ∀ {L : List PFml}, (∀ a, a ∈ L → M.S a → N.S a) →
    (∃ a, a ∈ L ∧ N.S a ∧ ¬ M.S a) → miss L N < miss L M
  | [], _, ⟨_, h, _⟩ => nomatch h
  | b :: L, h, ⟨a, ha, h1, h2⟩ => by
      have hL : ∀ a, a ∈ L → M.S a → N.S a := fun a ha => h a (.tail _ ha)
      have hb := h b (.head _)
      cases ha with
      | head =>
        have ih := miss_le hL
        unfold miss at ih ⊢
        simp only [List.filter_cons, h1, h2, not_true, not_false_iff, decide_true, decide_false, ite_true, List.length_cons]
        exact Nat.lt_succ_of_le ih
      | tail _ ha =>
        have ih := miss_lt hL ⟨a, ha, h1, h2⟩
        unfold miss at ih ⊢
        by_cases h3 : M.S b
        · simpa [List.filter_cons, h3, hb h3] using ih
        · by_cases h4 : N.S b
          · simp only [List.filter_cons, h3, h4, not_true, not_false_iff, decide_true, decide_false, ite_true, List.length_cons]
            exact Nat.lt_succ_of_lt ih
          · simpa [List.filter_cons, h3, h4] using ih

/-- The boxed formulas of a list. -/
def boxes (L : List PFml) : List PFml := L.filter fun a => match a with | .box _ => true | _ => false

theorem mem_boxes {L : List PFml} {a : PFml} : .box a ∈ boxes L ↔ .box a ∈ L := by
  simp [boxes, List.mem_filter]

theorem box_of_mem_boxes {L : List PFml} {b : PFml} (h : b ∈ boxes L) : ∃ a, b = .box a := by
  have := (List.mem_filter.1 h).2
  cases b with
  | box a => exact ⟨a, rfl⟩
  | _ => simp at this

/-- Every point of a tree is above every point of the root cluster. -/
theorem root_R {m : Nat} {v : Nat → Nat → Prop} {k : Forest} (j : Nat) (hj : j ≤ m) :
    ∀ x : Pt (cons m v k .nil), R (.here j hj) x
  | .here _ _ => .here
  | .kid y => .up y
  | .sib y => nomatch y

/-- `M` labels a point of the root cluster of a finite tree. -/
def Tree (L : List PFml) (M : calcS4.Mcs) : Prop :=
  ∃ (m : Nat) (v : Nat → Nat → Prop) (k : Forest) (lab : Pt (cons m v k .nil) → calcS4.Mcs),
    Fits L _ lab ∧ ∃ j hj, lab (.here j hj) = M

/-- Put finitely many trees next to each other. -/
theorem forest_of_trees (L : List PFml) : ∀ Ns : List calcS4.Mcs, (∀ N, N ∈ Ns → Tree L N) →
    ∃ (F : Forest) (lab : Pt F → calcS4.Mcs), Fits L F lab ∧ (∀ N, N ∈ Ns → ∃ x, lab x = N) ∧
      ∀ x, ∃ N, N ∈ Ns ∧ ∀ a, .box a ∈ L → N.S (.box a) → (lab x).S (.box a)
  | [], _ => ⟨.nil, fun x => (nomatch x), ⟨fun x => (nomatch x), fun x => (nomatch x), fun x => (nomatch x)⟩,
      fun _ h => (nomatch h), fun x => (nomatch x)⟩
  | N :: Ns, h => by
      obtain ⟨m, v, k, lab1, h1, j, hj, e⟩ := h N (.head _)
      obtain ⟨F, lab2, h2, h3, h4⟩ := forest_of_trees L Ns fun N hN => h N (.tail _ hN)
      let lab : Pt (cons m v k F) → calcS4.Mcs := fun
        | .here i hi => lab1 (.here i hi)
        | .kid x => lab1 (.kid x)
        | .sib x => lab2 x
      refine ⟨cons m v k F, lab, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · intro x p
        cases x with
        | here i hi => exact h1.val (.here i hi) p
        | kid x => exact h1.val (.kid x) p
        | sib x => exact h2.val x p
      · intro x y a hxy
        cases hxy with
        | here => exact h1.up _ _ a .here
        | up y => exact h1.up (.here _ _) (.kid y) a (.up y)
        | kid hxy => exact h1.up (.kid _) (.kid _) a (.kid hxy)
        | sib hxy => exact h2.up _ _ a hxy
      · intro x a ha hx
        cases x with
        | here i hi =>
          obtain ⟨y, hy, h⟩ := h1.ex (.here i hi) a ha hx
          cases hy with
          | @here _ _ _ _ _ j' _ hj' => exact ⟨.here j' hj', .here, h⟩
          | up y => exact ⟨.kid y, .up y, h⟩
        | kid x =>
          obtain ⟨y, hy, h⟩ := h1.ex (.kid x) a ha hx
          cases hy with
          | kid hy => exact ⟨_, .kid hy, h⟩
        | sib x =>
          obtain ⟨y, hy, h⟩ := h2.ex x a ha hx
          exact ⟨_, .sib hy, h⟩
      · intro N' hN
        cases hN with
        | head => exact ⟨.here j hj, e⟩
        | tail _ hN => exact (h3 N' hN).elim fun x hx => ⟨.sib x, hx⟩
      · intro x
        cases x with
        | here i hi => exact ⟨N, .head _, fun a ha hN => h1.up _ _ a (root_R j hj _) ha (e ▸ hN)⟩
        | kid x => exact ⟨N, .head _, fun a ha hN => h1.up _ _ a (root_R j hj (.kid x)) ha (e ▸ hN)⟩
        | sib x => exact (h4 x).imp fun N h => ⟨.tail _ h.1, h.2⟩

/-- Every maximal consistent set labels a root point of a finite tree. -/
theorem exists_tree (L : List PFml) (hL : ∀ a, .box a ∈ L → a ∈ L) : ∀ (n : Nat) (M : calcS4.Mcs), miss (boxes L) M < n → Tree L M := by
  intro n
  induction n with
  | zero => exact fun M h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro M hM
    -- The root cluster represents the sets above `M` with the same boxed formulas.
    obtain ⟨Ms, h1, h2⟩ := exists_reps L fun N => Calc.Mcs.Le M N ∧ ∀ a, a ∈ boxes L → N.S a → M.S a
    -- The trees above it represent the sets above `M` with more boxed formulas.
    obtain ⟨Ns, h3, h4⟩ := exists_reps L fun N => Calc.Mcs.Le M N ∧ ∃ a, a ∈ boxes L ∧ N.S a ∧ ¬ M.S a
    have hbox : ∀ {N : calcS4.Mcs}, Calc.Mcs.Le M N → ∀ a, a ∈ boxes L → M.S a → N.S a := by
      intro N hN a ha h
      obtain ⟨b, rfl⟩ := box_of_mem_boxes ha
      exact hN.box h
    obtain ⟨F, labF, hF, hN, hx⟩ := forest_of_trees L Ns fun N hN => ih N <|
      Nat.lt_of_lt_of_le (miss_lt (hbox (h3 N hN).1) (h3 N hN).2) (Nat.le_of_lt_succ hM)
    -- The labels of the root cluster.
    let r : Nat → calcS4.Mcs := fun j => (M :: Ms).getD j M
    have hr : ∀ j, Calc.Mcs.Le M (r j) ∧ ∀ a, a ∈ boxes L → (r j).S a → M.S a := by
      intro j
      have hr' : r j = M ∨ r j ∈ Ms := by
        by_cases hj : j < (M :: Ms).length
        · have e : r j = (M :: Ms)[j] := by
            simp only [r, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
          rw [e]; exact List.mem_cons.1 (List.getElem_mem hj)
        · left; simp only [r, List.getD_eq_getElem?_getD]
          rw [List.getElem?_eq_none (by omega)]; rfl
      rcases hr' with e | e
      · rw [e]; exact ⟨Calc.Mcs.Le.refl M, fun _ _ h => h⟩
      · exact h1 _ e
    have hr1 : ∀ N, N ∈ M :: Ms → ∃ j, j ≤ Ms.length ∧ r j = N := by
      intro N hN
      obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.1 hN
      refine ⟨j, by simpa [Nat.lt_succ_iff] using hj, ?_⟩
      simp only [r, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, e]; rfl
    let lab : Pt (cons Ms.length (fun j p => (r j).S (.atom p)) F .nil) → calcS4.Mcs := fun
      | .here j _ => r j
      | .kid x => labF x
      | .sib x => nomatch x
    refine ⟨_, _, F, lab, ⟨?_, ?_, ?_⟩, 0, Nat.zero_le _, rfl⟩
    · intro x p
      cases x with
      | here j hj => exact Iff.rfl
      | kid x => exact hF.val x p
      | sib x => exact nomatch x
    · intro x y a hxy ha h
      cases hxy with
      | here => exact (hr _).1.box ((hr _).2 _ (mem_boxes.2 ha) h)
      | up y =>
        obtain ⟨N, hN, hy⟩ := hx y
        exact hy a ha ((h3 N hN).1.box ((hr _).2 _ (mem_boxes.2 ha) h))
      | kid hxy => exact hF.up _ _ a hxy ha h
      | sib hxy => rename_i x _; exact nomatch x
    · intro x a ha h
      cases x with
      | kid x => obtain ⟨y, hy, h⟩ := hF.ex x a ha h; exact ⟨_, .kid hy, h⟩
      | sib x => exact nomatch x
      | here j hj =>
        -- Some set above `M` does not contain `a`.
        have hMa : ¬ M.S (.box a) := fun h' => h ((hr j).1.box h')
        obtain ⟨N, hMN, hNa⟩ : ∃ N, Calc.Mcs.Le M N ∧ ¬ N.S a :=
          Classical.byContradiction fun hn => hMa ((M.box).2 fun N hN =>
            Classical.byContradiction fun h => hn ⟨N, hN, h⟩)
        by_cases hb : ∃ b, b ∈ boxes L ∧ N.S b ∧ ¬ M.S b
        · obtain ⟨N', hN', e⟩ := h4 N ⟨hMN, hb⟩
          obtain ⟨y, rfl⟩ := hN N' hN'
          exact ⟨.kid y, .up y, fun h => hNa ((e a (hL a ha)).2 h)⟩
        · obtain ⟨N', hN', e⟩ := h2 N ⟨hMN, fun b hb' h => Classical.byContradiction fun hn => hb ⟨b, hb', h, hn⟩⟩
          obtain ⟨i, hi, rfl⟩ := hr1 N' (.tail _ hN')
          exact ⟨.here i hi, .here, fun h => hNa ((e a (hL a ha)).2 h)⟩

theorem sub_closed : ∀ (b a : PFml), .box a ∈ b.sub → a ∈ b.sub
  | .atom _, _, h => by simp [PFml.sub] at h
  | .bot, _, h => by simp [PFml.sub] at h
  | .and b c, a, h | .or b c, a, h | .imp b c, a, h => by
      simp only [PFml.sub, List.mem_cons, List.mem_append, reduceCtorEq, false_or] at h ⊢
      exact .inr (h.imp (sub_closed b a) (sub_closed c a))
  | .box b, a, h => by
      simp only [PFml.sub, List.mem_cons] at h ⊢
      rcases h with h | h
      · cases h; exact .inr (PFml.mem_sub _)
      · exact .inr (sub_closed b a h)

/-- **The finite model property.** If `S4` does not prove `a`, then `a` fails at a root point
of a finite tree of clusters. -/
theorem exists_countertree {a : PFml} (h : ¬ S4 a) : ∃ (m : Nat) (v : Nat → Nat → Prop) (k : Forest)
    (j : Nat) (hj : j ≤ m), ¬ Forest.Sat (.here j hj : Pt (cons m v k .nil)) a := by
  obtain ⟨M, hM⟩ : ∃ M : calcS4.Mcs, ¬ M.S a :=
    Classical.byContradiction fun hn => h (calcS4.prf_of_mcs fun M =>
      Classical.byContradiction fun h => hn ⟨M, h⟩)
  obtain ⟨m, v, k, lab, hf, j, hj, e⟩ := exists_tree a.sub (sub_closed a) _ M (Nat.lt_succ_self _)
  exact ⟨m, v, k, j, hj, fun h => hM (e ▸ (hf.truth a (fun _ h => h) _).1 h)⟩

end FMP

end QGrzCompanion
