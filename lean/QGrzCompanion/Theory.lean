import QGrzCompanion.Henkin

/-!
# Maximal consistent sets for logics above `S4`

The construction works for every calculus with modus ponens, necessitation and the axioms of
`S4`. It is used twice: for the propositional logic `S4`, and for predicate logics above `QS4`.
In the second case quantifiers are not treated in any special way.
-/

namespace QGrzCompanion

/-- A calculus above `S4` for formulas of some type `F`. -/
structure Calc (F : Type) where
  bot : F
  and : F → F → F
  or : F → F → F
  imp : F → F → F
  box : F → F
  Prf : F → Prop
  k : ∀ a b, Prf (imp a (imp b a))
  s : ∀ a b c, Prf (imp (imp a (imp b c)) (imp (imp a b) (imp a c)))
  andI : ∀ a b, Prf (imp a (imp b (and a b)))
  andL : ∀ a b, Prf (imp (and a b) a)
  andR : ∀ a b, Prf (imp (and a b) b)
  orL : ∀ a b, Prf (imp a (or a b))
  orR : ∀ a b, Prf (imp b (or a b))
  orE : ∀ a b c, Prf (imp (imp a c) (imp (imp b c) (imp (or a b) c)))
  dne : ∀ a, Prf (imp (imp (imp a bot) bot) a)
  boxK : ∀ a b, Prf (imp (box (imp a b)) (imp (box a) (box b)))
  boxT : ∀ a, Prf (imp (box a) a)
  box4 : ∀ a, Prf (imp (box a) (box (box a)))
  mp : ∀ {a b}, Prf (imp a b) → Prf a → Prf b
  nec : ∀ {a}, Prf a → Prf (box a)
  stage : Nat → List F
  mem_stage : ∀ a, ∃ n, a ∈ stage n

variable {F : Type} (C : Calc F)

namespace Calc

/-- The formula follows from the set `S` by modus ponens. -/
inductive Cn (S : F → Prop) : F → Prop
  | hyp {a} : S a → Cn S a
  | thm {a} : C.Prf a → Cn S a
  | mp {a b} : Cn S (C.imp a b) → Cn S a → Cn S b

/-- A maximal consistent set. -/
structure Mcs where
  S : F → Prop
  cn : ∀ a, C.Cn S a → S a
  cons : ¬ S C.bot
  max : ∀ a, S a ∨ S (C.imp a C.bot)

theorem self (a : F) : C.Prf (C.imp a a) :=
  C.mp (C.mp (C.s a (C.imp a a) a) (C.k a (C.imp a a))) (C.k a a)

variable {C}

theorem Cn.mono {S S' : F → Prop} (hs : ∀ a, S a → S' a) {a : F} (h : C.Cn S a) : C.Cn S' a := by
  induction h with
  | hyp h => exact .hyp (hs _ h)
  | thm h => exact .thm h
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2

theorem Cn.intro {S : F → Prop} {a b : F} (h : C.Cn (fun x => x = a ∨ S x) b) :
    C.Cn S (C.imp a b) := by
  induction h with
  | hyp h =>
    rcases h with rfl | h
    · exact .thm (C.self _)
    · exact .mp (.thm (C.k _ a)) (.hyp h)
  | thm h => exact .mp (.thm (C.k _ a)) (.thm h)
  | mp _ _ ih1 ih2 => exact .mp (.mp (.thm (C.s a _ _)) ih1) ih2

/-- **Lindenbaum's lemma.** A set that does not derive `c` lies in a maximal consistent set
without `c`. -/
theorem exists_mcs {S : F → Prop} {c : F} (h : ¬ C.Cn S c) : ∃ M : C.Mcs, (∀ a, S a → M.S a) ∧ ¬ M.S c := by
  classical
  -- Decide the formulas one list after another.
  let add : List F → F → List F := fun L a =>
    if C.Cn (fun x => x ∈ a :: L ∨ S x) c then L else a :: L
  have add_con : ∀ L a, ¬ C.Cn (fun x => x ∈ L ∨ S x) c → ¬ C.Cn (fun x => x ∈ add L a ∨ S x) c := by
    intro L a hL
    by_cases e : C.Cn (fun x => x ∈ a :: L ∨ S x) c
    · simpa only [add, e, ite_true] using hL
    · simpa only [add, e, ite_false] using e
  have add_sub : ∀ L a x, x ∈ L → x ∈ add L a := by
    intro L a x hx
    by_cases e : C.Cn (fun x => x ∈ a :: L ∨ S x) c
    · simpa only [add, e, ite_true] using hx
    · simpa only [add, e, ite_false] using List.mem_cons_of_mem a hx
  have adds : ∀ (as L : List F), ¬ C.Cn (fun x => x ∈ L ∨ S x) c →
      ¬ C.Cn (fun x => x ∈ as.foldl add L ∨ S x) c ∧ (∀ x, x ∈ L → x ∈ as.foldl add L) ∧
      ∀ a, a ∈ as → a ∈ as.foldl add L ∨ C.Cn (fun x => x ∈ a :: as.foldl add L ∨ S x) c := by
    intro as
    induction as with
    | nil => exact fun L hL => ⟨hL, fun _ hx => hx, fun _ h => nomatch h⟩
    | cons a as ih =>
      intro L hL
      obtain ⟨h1, h2, h3⟩ := ih (add L a) (add_con L a hL)
      refine ⟨h1, fun x hx => h2 x (add_sub L a x hx), fun b hb => ?_⟩
      cases hb with
      | tail _ hb => exact h3 b hb
      | head =>
        by_cases e : C.Cn (fun x => x ∈ a :: L ∨ S x) c
        · refine .inr (e.mono fun x hx => hx.imp_left fun hx => ?_)
          cases hx with
          | head => exact .head _
          | tail _ hx => exact .tail _ (h2 x (add_sub L a x hx))
        · exact .inl (h2 a (by simp only [add, e, ite_false]; exact .head _))
  let seq : Nat → List F := fun n => Nat.rec [] (fun n L => (C.stage n).foldl add L) n
  have hcon : ∀ n, ¬ C.Cn (fun x => x ∈ seq n ∨ S x) c := fun n => by
    induction n with
    | zero => exact fun h' => h (h'.mono fun x hx => hx.resolve_left fun h => nomatch h)
    | succ n ih => exact (adds (C.stage n) (seq n) ih).1
  have hsub : ∀ n x, x ∈ seq n → x ∈ seq (n + 1) := fun n => (adds (C.stage n) (seq n) (hcon n)).2.1
  have hmono : ∀ {n m}, n ≤ m → ∀ x, x ∈ seq n → x ∈ seq m := fun {n m} h => by
    induction h with
    | refl => exact fun _ h => h
    | step _ ih => exact fun x hx => hsub _ x (ih x hx)
  let M : F → Prop := fun x => ∃ n, x ∈ seq n ∨ S x
  have hfin : ∀ a, C.Cn M a → ∃ n, C.Cn (fun x => x ∈ seq n ∨ S x) a := by
    intro a ha
    induction ha with
    | hyp h => obtain ⟨n, h⟩ := h; exact ⟨n, .hyp h⟩
    | thm h => exact ⟨0, .thm h⟩
    | mp _ _ ih1 ih2 =>
      obtain ⟨n, h1⟩ := ih1; obtain ⟨m, h2⟩ := ih2
      exact ⟨n + m, .mp (h1.mono fun x hx => hx.imp_left (hmono (by omega) x))
        (h2.mono fun x hx => hx.imp_left (hmono (by omega) x))⟩
  have hc : ¬ C.Cn M c := fun h => (hfin c h).elim hcon
  have hout : ∀ a, ¬ M a → C.Cn M (C.imp a c) := by
    intro a ha
    obtain ⟨n, hn⟩ := C.mem_stage a
    have := ((adds (C.stage n) (seq n) (hcon n)).2.2 a hn).resolve_left fun h => ha ⟨n + 1, .inl h⟩
    refine Cn.intro (this.mono fun x hx => ?_)
    rcases hx with hx | hx
    · cases hx with
      | head => exact .inl rfl
      | tail _ hx => exact .inr ⟨n + 1, .inl hx⟩
    · exact .inr ⟨0, .inr hx⟩
  have hcn : ∀ a, C.Cn M a → M a := fun a ha => Classical.not_not.1 fun hn => hc (.mp (hout a hn) ha)
  have botE : ∀ a, C.Cn M (C.imp C.bot a) := fun a =>
    Cn.intro (.mp (.thm (C.dne a)) (Cn.intro (.hyp (.inr (.inl rfl)))))
  refine ⟨⟨M, hcn, fun hb => hc (.mp (botE c) (.hyp hb)), fun a => ?_⟩, fun a ha => ⟨0, .inr ha⟩, fun h => hc (.hyp h)⟩
  refine Classical.or_iff_not_imp_left.2 fun ha => hcn _ ?_
  -- From `a → c` we get `¬a`, because otherwise `¬a` derives `c` as well.
  refine Classical.byContradiction fun hn => hc ?_
  have h1 := hout a ha
  have h2 := hout _ fun h => hn (.hyp h)
  -- `(a → c)` and `(¬a → c)` give `c`.
  refine .mp (.thm (C.dne c)) (Cn.intro (S := M) ?_)
  have up : ∀ {x}, C.Cn M x → C.Cn (fun y => y = C.imp c C.bot ∨ M y) x := fun h => h.mono fun _ => .inr
  refine .mp (.hyp (.inl rfl)) (.mp (up h2) (Cn.intro ?_))
  exact .mp (.hyp (.inr (.inl rfl))) (.mp ((up h1).mono fun _ => .inr) (.hyp (.inl rfl)))

namespace Mcs

variable (M : C.Mcs)

theorem thm {a : F} (h : C.Prf a) : M.S a := M.cn _ (.thm h)

theorem mp {a b : F} (h : M.S (C.imp a b)) (ha : M.S a) : M.S b := M.cn _ (.mp (.hyp h) (.hyp ha))

theorem imp {a b : F} : M.S (C.imp a b) ↔ (M.S a → M.S b) := by
  refine ⟨M.mp, fun h => ?_⟩
  rcases M.max a with ha | ha
  · exact M.mp (M.thm (C.k _ _)) (h ha)
  · refine M.cn _ (Cn.intro (.mp (.thm (C.dne b)) (Cn.intro ?_)))
    exact .mp (.hyp (.inr (.inr ha))) (.hyp (.inr (.inl rfl)))

theorem and {a b : F} : M.S (C.and a b) ↔ M.S a ∧ M.S b :=
  ⟨fun h => ⟨M.mp (M.thm (C.andL _ _)) h, M.mp (M.thm (C.andR _ _)) h⟩,
    fun h => M.mp (M.mp (M.thm (C.andI _ _)) h.1) h.2⟩

theorem or {a b : F} : M.S (C.or a b) ↔ M.S a ∨ M.S b := by
  refine ⟨fun h => ?_, fun h => h.elim (M.mp (M.thm (C.orL _ _))) (M.mp (M.thm (C.orR _ _)))⟩
  refine Classical.byContradiction fun hn => M.cons ?_
  exact M.mp (M.mp (M.mp (M.thm (C.orE a b C.bot)) (M.imp.2 fun h => absurd (.inl h) hn))
    (M.imp.2 fun h => absurd (.inr h) hn)) h

/-- The order of the canonical model. -/
def Le (M N : C.Mcs) : Prop := ∀ a, M.S (C.box a) → N.S a

theorem Le.refl (M : C.Mcs) : Le M M := fun _ h => M.mp (M.thm (C.boxT _)) h

theorem Le.box {M N : C.Mcs} (h : Le M N) {a : F} (ha : M.S (C.box a)) : N.S (C.box a) :=
  h _ (M.mp (M.thm (C.box4 _)) ha)

theorem Le.trans {M N K : C.Mcs} (h1 : Le M N) (h2 : Le N K) : Le M K := fun _ h => h2 _ (h1.box h)

theorem box {a : F} : M.S (C.box a) ↔ ∀ N, Le M N → N.S a := by
  refine ⟨fun h N hN => hN a h, fun h => Classical.byContradiction fun hn => ?_⟩
  have : ¬ C.Cn (fun x => M.S (C.box x)) a := fun h' => hn <| by
    clear hn h
    induction h' with
    | hyp h => exact h
    | thm h => exact M.thm (C.nec h)
    | mp _ _ ih1 ih2 => exact M.mp (M.mp (M.thm (C.boxK _ _)) ih1) ih2
  obtain ⟨N, hN, ha⟩ := exists_mcs this
  exact ha (h N hN)

end Mcs

/-- A formula that belongs to all maximal consistent sets is a theorem. -/
theorem prf_of_mcs {a : F} (h : ∀ M : C.Mcs, M.S a) : C.Prf a := by
  refine Classical.byContradiction fun hn => ?_
  have : ¬ C.Cn (fun _ => False) a := fun h' => hn <| by
    clear hn h
    induction h' with
    | hyp h => exact h.elim
    | thm h => exact h
    | mp _ _ ih1 ih2 => exact C.mp ih1 ih2
  obtain ⟨M, _, ha⟩ := exists_mcs this
  exact ha (h M)

end Calc

end QGrzCompanion
