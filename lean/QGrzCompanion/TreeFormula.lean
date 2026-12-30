import QGrzCompanion.Propositional

/-!
# A formula for every finite tree of clusters

Let `F` be a finite tree of clusters. We define an intuitionistic sentence `treeFml F`. If a logic
above `QS4` does not prove `T (treeFml F)`, then the maximal consistent sets above some point can
be mapped onto `F`, and the map is definable by sentences. So every propositional formula that
fails in `F` has a substitution instance that the logic does not prove (`T_treeFml_of_instances`).

The tree number `o` of the forest uses the predicate letter `o` with different numbers of
arguments, that is, a propositional letter `r`, and unary letters `q` and `p 0, p 1, …`.
The letter `r` says that we are in the tree. An element `x` with `p j x` and without `q x`
indicates the point `j` of the root cluster. The formula makes sure that this can change again
and again, until we enter one of the trees above the cluster.
-/

namespace QGrzCompanion

namespace Forest

/-- The number of trees of a forest, including all trees inside. -/
def size : Forest → Nat
  | nil => 0
  | cons _ _ k s => 1 + size k + size s

/-- We are in the tree with number `o`. -/
abbrev lr (o : Nat) : IFml := .atom o []

/-- `q x`, where `x` is the variable `i`. -/
abbrev lq (o i : Nat) : IFml := .atom o [i]

/-- `p j x`, where `x` is the variable `i`. -/
abbrev lp (o j i : Nat) : IFml := .atom o (List.replicate (j + 2) i)

/-- `p 0 x ∨ … ∨ p (j - 1) x`, where `x` is the variable `i`. -/
def ps (o : Nat) : Nat → Nat → IFml
  | 0, _ => .bot
  | j + 1, i => .or (ps o j i) (lp o j i)

/-- We are in one of the trees of the forest. -/
def top : Forest → Nat → IFml
  | nil, _ => .bot
  | cons _ _ k s, o => .or (lr o) (top s (o + 1 + size k))

/-- If this formula fails at some world, then a world above has the point `j` of the cluster. -/
def E (o j : Nat) (g : IFml) : IFml :=
  .all (.imp (.and (lp o j 0) (.all (.imp (ps o j 0) (.or (lq o 0) (ps o j 1)))))
    (.or (.or (lq o 0) (ps o j 0)) g))

/-- From everywhere in the root cluster we can reach all its points. -/
def clus (m o : Nat) (g : IFml) : List IFml :=
  (List.range (m + 1)).map fun j => .imp (lr o) (.imp (E o j g) g)

/-- As long as `c` holds and `g` does not, we can enter each tree of the forest. -/
def entry : Forest → IFml → IFml → Nat → List IFml
  | nil, _, _, _ => []
  | cons _ _ k s, c, g, o =>
      .imp c (.imp (.imp (lr o) (top k (o + 1))) g) :: entry s c g (o + 1 + size k)

/-- The hypotheses for a forest. The first one says that its trees exclude each other. -/
def hyps : Forest → Nat → List IFml
  | nil, _ => []
  | cons m _ k s, o =>
      .imp (lr o) (.neg (top s (o + 1 + size k))) :: (clus m o (top k (o + 1))
        ++ (entry k (lr o) (top k (o + 1)) (o + 1) ++ (hyps k (o + 1) ++ hyps s (o + 1 + size k))))

/-- The formula for a tree with the root cluster `0, …, m`, and with the forest `k` above it. -/
def treeFml (m : Nat) (v : Nat → Nat → Prop) (k : Forest) : IFml :=
  (hyps (cons m v k nil) 0).foldr .imp (.imp (lr 0) (top k 1))

theorem ps_ren (o i : Nat) (f : Nat → Nat) : ∀ j, (ps o j i).ren f = ps o j (f i)
  | 0 => rfl
  | j + 1 => by simp [ps, IFml.ren, ps_ren o i f j]

theorem lp_ren (o j i : Nat) (f : Nat → Nat) : (lp o j i).ren f = lp o j (f i) := by
  simp [lp, IFml.ren]

theorem top_ren (f : Nat → Nat) : ∀ (F : Forest) (o : Nat), (top F o).ren f = top F o
  | nil, _ => rfl
  | cons _ _ _ s, _ => by simp [top, IFml.ren, top_ren f s]

end Forest

/-! ## Modal formulas as a calculus -/

namespace MFml

/-- Finite lists that together contain all formulas. -/
def stage : Nat → List MFml
  | 0 => [.bot]
  | n + 1 => stage n
      ++ ((List.range n).flatMap fun p => (vecs n n).map (.atom p))
      ++ ((stage n).flatMap fun a => (stage n).flatMap fun b => [.and a b, .or a b, .imp a b])
      ++ ((stage n).flatMap fun a => [.all a, .ex a, .box a])

theorem stage_mono {n m : Nat} (h : n ≤ m) {a : MFml} (ha : a ∈ stage n) : a ∈ stage m := by
  induction h with
  | refl => exact ha
  | step _ ih => simp only [stage, List.mem_append]; exact .inl (.inl (.inl ih))

theorem mem_stage : ∀ a : MFml, ∃ n, a ∈ stage n
  | .atom p xs => by
      obtain ⟨N, hN⟩ := (IFml.atom p xs).bound
      refine ⟨N + p + xs.length + 1 + 1, ?_⟩
      simp only [stage, List.mem_append]
      refine .inl (.inl (.inr (List.mem_flatMap.2 ⟨p, List.mem_range.2 (by omega), List.mem_map.2 ⟨xs, ?_, rfl⟩⟩)))
      exact mem_vecs (by omega) fun x hx => by have := hN x hx; omega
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
  | .all a => by
      obtain ⟨n, hn⟩ := mem_stage a
      refine ⟨n + 1, ?_⟩
      simp only [stage, List.mem_append]
      exact .inr (List.mem_flatMap.2 ⟨a, hn, by simp⟩)
  | .ex a => by
      obtain ⟨n, hn⟩ := mem_stage a
      refine ⟨n + 1, ?_⟩
      simp only [stage, List.mem_append]
      exact .inr (List.mem_flatMap.2 ⟨a, hn, by simp⟩)
  | .box a => by
      obtain ⟨n, hn⟩ := mem_stage a
      refine ⟨n + 1, ?_⟩
      simp only [stage, List.mem_append]
      exact .inr (List.mem_flatMap.2 ⟨a, hn, by simp⟩)

end MFml

/-- A predicate logic above `QS4` as a calculus. -/
def calcQ (Ax : MFml → Prop) : Calc MFml where
  bot := .bot
  and := .and
  or := .or
  imp := .imp
  box := .box
  Prf := MPrf Ax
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
  stage := MFml.stage
  mem_stage := MFml.mem_stage

/-! ## Two derivations in predicate logic -/

local macro "hyp" : term => `(Der.hyp (by first
  | exact .head _
  | exact .tail _ (.head _)
  | exact .tail _ (.tail _ (.head _))
  | exact .tail _ (.tail _ (.tail _ (.head _)))
  | exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

section Derivations

variable {Ax : MFml → Prop} {P Q S : Nat → MFml} {c : MFml}

/-- Suppose that `g` holds wherever some `x` has `P x ∧ ¬Q x` and no `x` has `S x ∧ ¬Q x`. Then
`∀y(P y ∧ ∀x(S x → Q x ∨ S y) → Q y ∨ S y ∨ g)`. -/
theorem E_of (hP : ∀ i f, (P i).ren f = P (f i)) (hQ : ∀ i f, (Q i).ren f = Q (f i))
    (hS : ∀ i f, (S i).ren f = S (f i)) (hc : ∀ f, c.ren f = c) :
    Der Ax [.box (.imp (.and (.ex (.and (P 0) (.neg (Q 0)))) (.neg (.ex (.and (S 0) (.neg (Q 0)))))) c)]
      (.box (.all (.box (.imp (.and (P 0) (.box (.all (.box (.imp (S 0) (.or (Q 0) (S 1)))))))
        (.or (.or (Q 0) (S 0)) c))))) := by
  have e1 : up Nat.succ 0 = 0 := rfl
  have e2 : up Nat.succ 1 = 2 := rfl
  have e3 : inst 0 0 = 0 := rfl
  have e4 : inst 0 2 = 1 := rfl
  refine .boxAll (.contra ?_)
  simp only [List.map, MFml.sh, MFml.ren, hP, hQ, hS, hc, e1]
  refine .mp (a := .or (.or (Q 0) (S 0)) c) hyp (.orR (.mp (.unbox hyp) (.andI ?_ (.intro ?_))))
  · refine .mp (.thm (.exI _ 0)) ?_
    simp only [MFml.ren, hP, hQ, e3]
    refine .andI (.andL (b := .box (.all (.box (.imp (S 0) (.or (Q 0) (S 1)))))) hyp) (.intro ?_)
    exact .mp (a := .or (.or (Q 0) (S 0)) c) hyp (.orL (.orL hyp))
  · refine .exE (a := .and (S 0) (.neg (Q 0))) hyp ?_
    simp only [List.map, MFml.sh, MFml.ren, hP, hQ, hS, hc, e1, e2]
    have h1 : Der Ax [.and (S 0) (.neg (Q 0)), .ex (.and (S 0) (.neg (Q 0))),
        .imp (.or (.or (Q (Nat.succ 0)) (S (Nat.succ 0))) c) .bot,
        .and (P (Nat.succ 0)) (.box (.all (.box (.imp (S 0) (.or (Q 0) (S 2)))))),
        .box (.imp (.and (.ex (.and (P 0) (.neg (Q 0)))) (.neg (.ex (.and (S 0) (.neg (Q 0)))))) c)]
        (.imp (S 0) (.or (Q 0) (S 1))) := by
      have := Der.allE 0 (Der.unbox (Der.andR (Der.hyp (Ax := Ax)
        (G := [.and (S 0) (.neg (Q 0)), .ex (.and (S 0) (.neg (Q 0))),
        .imp (.or (.or (Q (Nat.succ 0)) (S (Nat.succ 0))) c) .bot,
        .and (P (Nat.succ 0)) (.box (.all (.box (.imp (S 0) (.or (Q 0) (S 2)))))),
        .box (.imp (.and (.ex (.and (P 0) (.neg (Q 0)))) (.neg (.ex (.and (S 0) (.neg (Q 0)))))) c)])
        (a := .and (P (Nat.succ 0)) (.box (.all (.box (.imp (S 0) (.or (Q 0) (S 2))))))) (by simp))))
      simp only [MFml.ren, hQ, hS, e3, e4] at this
      exact .unbox this
    refine .orE (.mp h1 (.andL (b := .neg (Q 0)) hyp)) ?_ ?_
    · exact .mp (a := Q 0) (.andR (a := S 0) hyp) hyp
    · exact .mp (a := .or (.or (Q 1) (S 1)) c) hyp (.orL (.orR hyp))

/-- Split an existential statement about a disjunction. -/
theorem ex_or : MPrf Ax (.imp (.ex (.and (.or (S 0) (P 0)) (.neg (Q 0))))
    (.or (.ex (.and (S 0) (.neg (Q 0)))) (.ex (.and (P 0) (.neg (Q 0)))))) := by
  refine Der.closed (.intro (.exE (a := .and (.or (S 0) (P 0)) (.neg (Q 0))) hyp ?_))
  refine .orE (a := S 0) (b := P 0) (.andL (b := .neg (Q 0)) hyp) (.orL ?_) (.orR ?_)
  · refine .mp (.thm (.exI ((MFml.and (S 0) (.neg (Q 0))).ren (up Nat.succ)) 0)) ?_
    rw [MFml.ren_up_inst]
    exact .andI hyp (.andR (a := .or (S 0) (P 0)) hyp)
  · refine .mp (.thm (.exI ((MFml.and (P 0) (.neg (Q 0))).ren (up Nat.succ)) 0)) ?_
    rw [MFml.ren_up_inst]
    exact .andI hyp (.andR (a := .or (S 0) (P 0)) hyp)

/-- Weaken an existential statement. -/
theorem ex_mono {a b : MFml} (h : MPrf Ax (.imp a b)) : MPrf Ax (.imp (.ex a) (.ex b)) := by
  refine Der.closed (.intro (.exE (a := a) hyp ?_))
  refine .mp (.thm (.exI (b.ren (up Nat.succ)) 0)) ?_
  rw [MFml.ren_up_inst]
  exact .mp (.thm h) hyp

end Derivations

end QGrzCompanion
