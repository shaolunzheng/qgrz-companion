import QGrzCompanion.TreeFormula
import QGrzCompanion.Kripke

/-!
# `QInt` does not prove the formula of a tree

For every finite tree of clusters there is a Kripke model with constant domain `Nat` that
refutes the formula of the tree. Each cluster `0, …, m` is replaced by a copy of the chain
`(Nat, ≤)`, and the stage `n` of the chain stands for the point `n mod (m + 1)`. The element
`n` indicates this point at the stage `n`, and at no other stage.
-/

namespace QGrzCompanion

namespace Forest

/-- The trees of a forest, including all trees inside. -/
inductive Nd : Forest → Type
  | here {m val k s} : Nd (cons m val k s)
  | kid {m val k s} : Nd k → Nd (cons m val k s)
  | sib {m val k s} : Nd s → Nd (cons m val k s)

/-- The tree `b` is strictly above the root cluster of the tree `a`. -/
def Lt : {F : Forest} → Nd F → Nd F → Prop
  | cons _ _ _ _, .here, .kid _ => True
  | cons _ _ _ _, .kid a, .kid b => Lt a b
  | cons _ _ _ _, .sib a, .sib b => Lt a b
  | cons _ _ _ _, _, _ => False

theorem Lt.trans : ∀ {F : Forest} {a b c : Nd F}, Lt a b → Lt b c → Lt a c
  | cons _ _ _ _, .here, .kid _, .kid _, _, _ => trivial
  | cons _ _ k _, .kid a, .kid b, .kid c, h1, h2 => Lt.trans (F := k) (a := a) (b := b) (c := c) h1 h2
  | cons _ _ _ s, .sib a, .sib b, .sib c, h1, h2 => Lt.trans (F := s) (a := a) (b := b) (c := c) h1 h2
  | cons _ _ _ _, .kid _, .kid _, .here, _, h2 => h2.elim
  | cons _ _ _ _, .kid _, .kid _, .sib _, _, h2 => h2.elim

/-- The order of the model. -/
def Rm {F : Forest} (x y : Nd F × Nat) : Prop := (x.1 = y.1 ∧ x.2 ≤ y.2) ∨ Lt x.1 y.1

/-- The Kripke frame of the model. -/
def frame (F : Forest) : Frame where
  W := Nd F × Nat
  R := Rm
  refl _ := .inl ⟨rfl, Nat.le_refl _⟩
  trans {x y z} h1 h2 := by
    rcases h1 with ⟨e1, h1⟩ | h1 <;> rcases h2 with ⟨e2, h2⟩ | h2
    · exact .inl ⟨e1.trans e2, Nat.le_trans h1 h2⟩
    · exact .inr (e1 ▸ h2)
    · exact .inr (e2 ▸ h1)
    · exact .inr (h1.trans h2)

/-- Which atoms with the letter `o'` hold at the stage `n` of a chain. -/
def stageVal (m n : Nat) : List Nat → Prop
  | [] => True
  | [x] => x < n
  | x :: _ :: xs => x < n ∨ (x = n ∧ n % (m + 1) = xs.length)

/-- The valuation of the model. The first tree of the forest has the number `o`. -/
def mval : {F : Forest} → Nat → Nd F → Nat → Nat → List Nat → Prop
  | cons m _ _ _, o, .here, n, o', xs => o' = o ∧ stageVal m n xs
  | cons _ _ _ _, o, .kid a, n, o', xs => o' = o ∨ mval (o + 1) a n o' xs
  | cons _ _ k _, o, .sib a, n, o', xs => mval (o + 1 + size k) a n o' xs

/-- The letters of a forest have numbers in the expected range. -/
theorem mval_range : ∀ {F : Forest} {o : Nat} {a : Nd F} {n o' : Nat} {xs : List Nat},
    mval o a n o' xs → o ≤ o' ∧ o' < o + size F
  | cons _ _ k s, o, .here, _, _, _, h => by
      have := h.1; simp only [size]; omega
  | cons _ _ k s, o, .kid a, _, _, _, h => by
      rcases h with h | h
      · simp only [size]; omega
      · have := mval_range h; simp only [size]; omega
  | cons _ _ k s, o, .sib a, _, _, _, h => by
      have := mval_range (F := s) h; simp only [size]; omega

theorem mval_lt : ∀ {F : Forest} {o : Nat} {a b : Nd F} {n n' o' : Nat} {xs : List Nat},
    Lt a b → mval o a n o' xs → mval o b n' o' xs
  | cons _ _ _ _, _, .here, .kid _, _, _, _, _, _, h => .inl h.1
  | cons _ _ k _, _, .kid a, .kid b, _, _, _, _, hl, h => h.imp_right (mval_lt (F := k) (a := a) (b := b) hl)
  | cons _ _ _ s, _, .sib a, .sib b, _, _, _, _, hl, h => mval_lt (F := s) (a := a) (b := b) hl h

theorem stageVal_mono {m n n' : Nat} (hn : n ≤ n') : ∀ {xs : List Nat}, stageVal m n xs → stageVal m n' xs
  | [], _ => trivial
  | [_], h => Nat.lt_of_lt_of_le h hn
  | x :: _ :: xs, h => by
      rcases h with h | ⟨h1, h2⟩
      · exact .inl (Nat.lt_of_lt_of_le h hn)
      · rcases Nat.lt_or_eq_of_le hn with h | rfl
        · exact .inl (h1 ▸ h)
        · exact .inr ⟨h1, h2⟩

theorem mval_le : ∀ {F : Forest} {o : Nat} {a : Nd F} {n n' o' : Nat} {xs : List Nat},
    n ≤ n' → mval o a n o' xs → mval o a n' o' xs
  | cons _ _ _ _, _, .here, _, _, _, _, hn, h => ⟨h.1, stageVal_mono hn h.2⟩
  | cons _ _ k _, _, .kid a, _, _, _, _, hn, h => h.imp_right (mval_le (F := k) (a := a) hn)
  | cons _ _ _ s, _, .sib a, _, _, _, _, hn, h => mval_le (F := s) (a := a) hn h

/-! ## The hypotheses hold

We prove this for all forests inside the given tree at once. The forest `F` sits inside a
larger model by a map `ι`. -/

section Inside

variable {W : Frame} {V : W.Val}

/-- The forest `F`, with letters from number `o` on, sits inside the model. -/
structure Inside (V : W.Val) (F : Forest) (o : Nat) (ι : Nd F → Nat → W.W) : Prop where
  up : ∀ a n w, W.R (ι a n) w → ∃ b n', w = ι b n' ∧ Rm (a, n) (b, n')
  mono : ∀ a n b n', Rm (a, n) (b, n') → W.R (ι a n) (ι b n')
  val : ∀ a n o' xs, o ≤ o' → o' < o + size F → (V (ι a n) o' xs ↔ mval o a n o' xs)
  out : ∀ w o' xs, o ≤ o' → o' < o + size F → V w o' xs → ∃ a n, w = ι a n

variable {m : Nat} {v : Nat → Nat → Prop} {k s : Forest} {o : Nat} {ι : Nd (cons m v k s) → Nat → W.W}

theorem Inside.kid (h : Inside V (cons m v k s) o ι) : Inside V k (o + 1) fun a => ι (.kid a) where
  up a n w hw := by
    obtain ⟨b, n', e, h'⟩ := h.up _ _ _ hw
    rcases h' with ⟨e', h'⟩ | h'
    · cases e'; exact ⟨a, n', e, .inl ⟨rfl, h'⟩⟩
    · cases b with
      | here => exact h'.elim
      | sib b => exact h'.elim
      | kid b => exact ⟨b, n', e, .inr h'⟩
  mono a n b n' h' := h.mono _ _ _ _ <| h'.imp (fun h => ⟨congrArg Nd.kid h.1, h.2⟩) id
  val a n o' xs h1 h2 := by
    refine (h.val (.kid a) n o' xs (by omega) (by simp only [size]; omega)).trans ?_
    exact ⟨fun h => h.resolve_left (by omega), .inr⟩
  out w o' xs h1 h2 hv := by
    obtain ⟨a, n, rfl⟩ := h.out w o' xs (by omega) (by simp only [size]; omega) hv
    have hv := (h.val a n o' xs (by omega) (by simp only [size]; omega)).1 hv
    cases a with
    | here => have := hv.1; omega
    | kid a => exact ⟨a, n, rfl⟩
    | sib a => have := mval_range (F := s) hv; omega

theorem Inside.sib (h : Inside V (cons m v k s) o ι) :
    Inside V s (o + 1 + size k) fun a => ι (.sib a) where
  up a n w hw := by
    obtain ⟨b, n', e, h'⟩ := h.up _ _ _ hw
    rcases h' with ⟨e', h'⟩ | h'
    · cases e'; exact ⟨a, n', e, .inl ⟨rfl, h'⟩⟩
    · cases b with
      | here => exact h'.elim
      | kid b => exact h'.elim
      | sib b => exact ⟨b, n', e, .inr h'⟩
  mono a n b n' h' := h.mono _ _ _ _ <| h'.imp (fun h => ⟨congrArg Nd.sib h.1, h.2⟩) id
  val a n o' xs h1 h2 := h.val (.sib a) n o' xs (by omega) (by simp only [size]; omega)
  out w o' xs h1 h2 hv := by
    obtain ⟨a, n, rfl⟩ := h.out w o' xs (by omega) (by simp only [size]; omega) hv
    have hv := (h.val a n o' xs (by omega) (by simp only [size]; omega)).1 hv
    cases a with
    | here => have := hv.1; omega
    | sib a => exact ⟨a, n, rfl⟩
    | kid a =>
      rcases hv with hv | hv
      · omega
      · have := mval_range (F := k) hv; omega

/-- Every world of the forest knows that it is in the forest, and no other world does. -/
theorem forces_top : ∀ {F : Forest} {o : Nat} {ι : Nd F → Nat → W.W}, Inside V F o ι → ∀ w e,
    (Forces W V w e (top F o) ↔ ∃ a n, w = ι a n)
  | nil, _, _, _, _, _ => ⟨fun h => h.elim, fun ⟨a, _⟩ => nomatch a⟩
  | cons m v k s, o, ι, h, w, e => by
      constructor
      · rintro (hw | hw)
        · exact h.out w o [] (Nat.le_refl _) (by simp only [size]; omega) hw
        · obtain ⟨a, n, e⟩ := (forces_top h.sib w e).1 hw
          exact ⟨_, _, e⟩
      · rintro ⟨a, n, rfl⟩
        cases a with
        | here => exact .inl ((h.val _ _ o [] (Nat.le_refl _) (by simp only [size]; omega)).2 ⟨rfl, trivial⟩)
        | kid a => exact .inl ((h.val _ _ o [] (Nat.le_refl _) (by simp only [size]; omega)).2 (.inl rfl))
        | sib a => exact .inr ((forces_top h.sib _ e).2 ⟨a, n, rfl⟩)

/-- We are in the first tree. -/
theorem forces_lr (h : Inside V (cons m v k s) o ι) (w e) :
    Forces W V w e (lr o) ↔ (∃ n, w = ι .here n) ∨ ∃ a n, w = ι (.kid a) n := by
  constructor
  · intro hw
    have hw : V w o [] := hw
    obtain ⟨a, n, rfl⟩ := h.out w o [] (Nat.le_refl _) (by simp only [size]; omega) hw
    cases a with
    | here => exact .inl ⟨n, rfl⟩
    | kid a => exact .inr ⟨a, n, rfl⟩
    | sib a =>
      have := (h.val (.sib a) n o [] (Nat.le_refl _) (by simp only [size]; omega)).1 hw
      have := mval_range (F := s) this
      omega
  · rintro (⟨n, rfl⟩ | ⟨a, n, rfl⟩)
    · exact (h.val _ _ o [] (Nat.le_refl _) (by simp only [size]; omega)).2 ⟨rfl, trivial⟩
    · exact (h.val _ _ o [] (Nat.le_refl _) (by simp only [size]; omega)).2 (.inl rfl)

/-- In the first tree the letter `o` holds everywhere above the root cluster. -/
theorem Inside.val_kid (h : Inside V (cons m v k s) o ι) (a : Nd k) (n : Nat) (xs : List Nat) :
    V (ι (.kid a) n) o xs :=
  (h.val _ _ o xs (Nat.le_refl _) (by simp only [size]; omega)).2 (.inl rfl)

theorem Inside.val_here (h : Inside V (cons m v k s) o ι) (n : Nat) (xs : List Nat) :
    V (ι .here n) o xs ↔ stageVal m n xs :=
  (h.val _ _ o xs (Nat.le_refl _) (by simp only [size]; omega)).trans ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

theorem forces_lp_here (h : Inside V (cons m v k s) o ι) (n j i : Nat) (e) :
    Forces W V (ι .here n) e (lp o j i) ↔ e i < n ∨ (e i = n ∧ n % (m + 1) = j) := by
  show V (ι .here n) o ((List.replicate (j + 2) i).map e) ↔ _
  rw [h.val_here, List.map_replicate]
  simp [List.replicate_succ, stageVal]

theorem forces_ps (w : W.W) (e) (i : Nat) : ∀ j, Forces W V w e (ps o j i) ↔
    ∃ l, l < j ∧ Forces W V w e (lp o l i)
  | 0 => ⟨fun h => h.elim, fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)⟩
  | j + 1 => by
      refine (or_congr (forces_ps w e i j) Iff.rfl).trans ⟨?_, ?_⟩
      · rintro (⟨l, hl, h⟩ | h)
        · exact ⟨l, Nat.lt_succ_of_lt hl, h⟩
        · exact ⟨j, Nat.lt_succ_self j, h⟩
      · rintro ⟨l, hl, h⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
        · exact .inl ⟨l, hl, h⟩
        · exact .inr h

/-- In the root cluster we have not entered a tree above it. -/
theorem not_top_here (h : Inside V (cons m v k s) o ι) (n : Nat) (e) :
    ¬ Forces W V (ι .here n) e (top k (o + 1)) := by
  intro ht
  obtain ⟨a, n', e'⟩ := (forces_top h.kid _ e).1 ht
  have h1 : V (ι .here n) o [n] := by rw [e']; exact h.val_kid a n' [n]
  exact Nat.lt_irrefl n ((h.val_here n [n]).1 h1)

/-- The worlds above a world of the root cluster. -/
theorem Inside.up_here (h : Inside V (cons m v k s) o ι) {n : Nat} {w : W.W} (hw : W.R (ι .here n) w) :
    (∃ n', n ≤ n' ∧ w = ι .here n') ∨ ∃ a n', w = ι (.kid a) n' := by
  obtain ⟨b, n', e, h'⟩ := h.up _ _ _ hw
  rcases h' with ⟨e', h'⟩ | h'
  · cases e'; exact .inl ⟨n', h', e⟩
  · cases b with
    | here => exact h'.elim
    | sib b => exact h'.elim
    | kid b => exact .inr ⟨b, n', e⟩

/-- The formula `E` fails at every stage of the root cluster, for every point `j`. -/
theorem not_E (h : Inside V (cons m v k s) o ι) {n j : Nat} (hj : j ≤ m) (e) :
    ¬ Forces W V (ι .here n) e (E o j (top k (o + 1))) := by
  intro hE
  -- Go to a later stage `t` that stands for `j`, and take the element `t`.
  let t := j + (m + 1) * n
  have ht : t % (m + 1) = j := by
    show (j + (m + 1) * n) % (m + 1) = j
    rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le hj)
  have hnt : n ≤ t := by
    have : 1 * n ≤ (m + 1) * n := Nat.mul_le_mul_right n (by omega)
    show n ≤ j + (m + 1) * n
    omega
  have hr : W.R (ι .here n) (ι .here t) := h.mono _ _ _ _ (.inl ⟨rfl, hnt⟩)
  have h1 := hE _ hr t _ (W.refl _) ⟨(forces_lp_here h t j 0 _).2 (.inr ⟨rfl, ht⟩), ?_⟩
  · rcases h1 with (h1 | h1) | h1
    · exact Nat.lt_irrefl t ((h.val_here t [t]).1 h1)
    · obtain ⟨l, hl, h1⟩ := (forces_ps _ _ 0 j).1 h1
      rcases (forces_lp_here h t l 0 _).1 h1 with h1 | ⟨_, h1⟩
      · exact Nat.lt_irrefl t h1
      · omega
    · exact not_top_here h t _ h1
  · intro w hw x u hu hp
    have hu : W.R (ι .here t) u := W.trans hw hu
    rcases h.up_here hu with ⟨t', ht', rfl⟩ | ⟨a, n', rfl⟩
    · obtain ⟨l, hl, hp⟩ := (forces_ps _ _ 0 j).1 hp
      rcases (forces_lp_here h t' l 0 _).1 hp with hp | ⟨_, hp⟩
      · exact .inl ((h.val_here t' [x]).2 hp)
      · refine .inr ((forces_ps _ _ 1 j).2 ⟨l, hl, (forces_lp_here h t' l 1 _).2 (.inl ?_)⟩)
        show t < t'
        exact Nat.lt_of_le_of_ne ht' fun e' => by rw [← e', ht] at hp; omega
    · exact .inl (h.val_kid a n' [x])

/-- The formulas that let us enter the trees of a forest. -/
theorem entry_holds (hV : Persistent W V) : ∀ {F : Forest} {o : Nat} {ι : Nd F → Nat → W.W} {c g : IFml},
    Inside V F o ι →
    (∀ w e, Forces W V w e c → Forces W V w e g ∨ ∀ a n, W.R w (ι a n)) →
    (∀ a n e, Forces W V (ι a n) e g) → ∀ x, x ∈ entry F c g o → ∀ w e, Forces W V w e x
  | nil, _, _, _, _, _, _, _, _, h => nomatch h
  | cons m v k s, o, ι, c, g, h, hc, hg, x, hx => by
      cases hx with
      | tail _ hx =>
        exact entry_holds hV h.sib (fun w e hw => (hc w e hw).imp_right fun h a n => h _ n)
          (fun a n e => hg _ n e) x hx
      | head =>
        intro w e u hu hcu z hz hr
        rcases hc z e (hcu.mono hV c hz) with h1 | h1
        · exact h1
        · refine absurd (hr _ (h1 .here 0) ?_) (not_top_here h 0 e)
          exact (forces_lr h _ e).2 (.inl ⟨0, rfl⟩)

/-- All hypotheses for a forest inside a model hold in this model. -/
theorem hyps_hold (hV : Persistent W V) : ∀ {F : Forest} {o : Nat} {ι : Nd F → Nat → W.W},
    Inside V F o ι → ∀ x, x ∈ hyps F o → ∀ w e, Forces W V w e x
  | nil, _, _, _, _, h => nomatch h
  | cons m v k s, o, ι, h, x, hx => by
      have hg : ∀ a n e, Forces W V (ι (.kid a) n) e (top k (o + 1)) :=
        fun a n e => (forces_top h.kid _ e).2 ⟨a, n, rfl⟩
      simp only [hyps, List.mem_cons, List.mem_append] at hx
      rcases hx with rfl | hx | hx | hx | hx
      · -- The trees exclude each other.
        intro w e u _ hr z hz hs
        obtain ⟨a, n, rfl⟩ := (forces_top h.sib _ e).1 hs
        have h1 : V (ι (.sib a) n) o [] := Forces.mono hV (lr o) hz hr
        have := (h.val (.sib a) n o [] (Nat.le_refl _) (by simp only [size]; omega)).1 h1
        have := mval_range (F := s) this
        omega
      · -- All points of the root cluster can be reached.
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
        intro w e u _ hr z hz hE
        rcases (forces_lr h z e).1 (hr.mono hV (lr o) hz) with ⟨n, rfl⟩ | ⟨a, n, rfl⟩
        · exact absurd hE (not_E h (Nat.le_of_lt_succ (List.mem_range.1 hj)) e)
        · exact hg a n e
      · refine entry_holds hV h.kid (fun w e hw => ?_) hg x hx
        rcases (forces_lr h w e).1 hw with ⟨n, rfl⟩ | ⟨a, n, rfl⟩
        · exact .inr fun a n' => h.mono _ _ _ _ (.inr trivial)
        · exact .inl (hg a n e)
      · exact hyps_hold hV h.kid x hx
      · exact hyps_hold hV h.sib x hx

end Inside

/-- The model of a tree. -/
def treeVal (F : Forest) : (frame F).Val := fun w o xs => mval 0 w.1 w.2 o xs

theorem treeVal_persistent (F : Forest) : Persistent (frame F) (treeVal F) := by
  intro w u p xs h hw
  rcases h with ⟨e, h⟩ | h
  · have := mval_le h hw
    show mval 0 u.1 u.2 p xs
    rwa [← e]
  · exact mval_lt h hw

theorem treeVal_inside (F : Forest) : Inside (W := frame F) (treeVal F) F 0 fun a n => (a, n) where
  up _ _ w h := ⟨w.1, w.2, rfl, h⟩
  mono _ _ _ _ h := h
  val _ _ _ _ _ _ := Iff.rfl
  out w _ _ _ _ _ := ⟨w.1, w.2, rfl⟩

/-- **The countermodel.** The formula of a tree is not valid on the frame of the tree. -/
theorem not_validOn_tree (m : Nat) (v : Nat → Nat → Prop) (k : Forest) :
    ¬ ValidOn (frame (cons m v k nil)) (treeFml m v k) := by
  intro H
  have hV := treeVal_persistent (cons m v k nil)
  have h := treeVal_inside (cons m v k nil)
  have h1 := H _ hV (.here, 0) id
  -- Remove the hypotheses, which hold everywhere.
  have h2 : ∀ (L : List IFml) (c : IFml) (w : (frame (cons m v k nil)).W), (∀ x, x ∈ L → ∀ w e,
      Forces _ (treeVal (cons m v k nil)) w e x) → Forces _ (treeVal (cons m v k nil)) w id (L.foldr .imp c) →
      Forces _ (treeVal (cons m v k nil)) w id c := by
    intro L c w hL
    induction L with
    | nil => exact id
    | cons b L ih =>
      exact fun h => ih (fun x hx => hL x (.tail _ hx)) (h w ((frame _).refl w) (hL b (.head _) w id))
  have h3 := h2 _ _ _ (hyps_hold hV h) h1
  exact not_top_here h 0 id (h3 _ ((frame _).refl _) ((forces_lr h _ id).2 (.inl ⟨0, rfl⟩)))

end Forest

end QGrzCompanion
