import QGrzCompanion.Embedding

/-!
# Prime theories of intuitionistic predicate logic

This file extends a set of formulas that does not derive a formula `c` to a deductively closed
prime set with witnesses that does not contain `c` (`exists_prime`). The construction is the
one of Henkin and Lindenbaum. The variables with odd numbers serve as witnesses.
-/

namespace QGrzCompanion

namespace IFml

/-! ## Free variables and renamings -/

/-- The variable `n` occurs free in the formula. -/
def Free : Nat → IFml → Prop
  | n, atom _ xs => n ∈ xs
  | _, bot => False
  | n, and a b => Free n a ∨ Free n b
  | n, or a b => Free n a ∨ Free n b
  | n, imp a b => Free n a ∨ Free n b
  | n, all a => Free (n + 1) a
  | n, ex a => Free (n + 1) a

theorem ren_congr : ∀ (a : IFml) {f h : Nat → Nat}, (∀ n, Free n a → f n = h n) → a.ren f = a.ren h
  | atom p xs, f, h, H => by simp only [ren]; rw [List.map_congr_left H]
  | bot, _, _, _ => rfl
  | and a b, _, _, H => by
      simp only [ren]; rw [ren_congr a fun n hn => H n (.inl hn), ren_congr b fun n hn => H n (.inr hn)]
  | or a b, _, _, H => by
      simp only [ren]; rw [ren_congr a fun n hn => H n (.inl hn), ren_congr b fun n hn => H n (.inr hn)]
  | imp a b, _, _, H => by
      simp only [ren]; rw [ren_congr a fun n hn => H n (.inl hn), ren_congr b fun n hn => H n (.inr hn)]
  | all a, _, _, H => by
      simp only [ren]; rw [ren_congr a fun n hn => ?_]
      cases n with
      | zero => rfl
      | succ n => exact congrArg (· + 1) (H n hn)
  | ex a, _, _, H => by
      simp only [ren]; rw [ren_congr a fun n hn => ?_]
      cases n with
      | zero => rfl
      | succ n => exact congrArg (· + 1) (H n hn)

theorem free_ren : ∀ (a : IFml) {f : Nat → Nat} {m : Nat}, Free m (a.ren f) → ∃ n, Free n a ∧ f n = m
  | atom p xs, _, _, h => by simpa [Free, ren] using h
  | bot, _, _, h => h.elim
  | and a b, _, _, h => by
      rcases h with h | h
      · exact (free_ren a h).imp fun _ h => ⟨.inl h.1, h.2⟩
      · exact (free_ren b h).imp fun _ h => ⟨.inr h.1, h.2⟩
  | or a b, _, _, h => by
      rcases h with h | h
      · exact (free_ren a h).imp fun _ h => ⟨.inl h.1, h.2⟩
      · exact (free_ren b h).imp fun _ h => ⟨.inr h.1, h.2⟩
  | imp a b, _, _, h => by
      rcases h with h | h
      · exact (free_ren a h).imp fun _ h => ⟨.inl h.1, h.2⟩
      · exact (free_ren b h).imp fun _ h => ⟨.inr h.1, h.2⟩
  | all a, f, m, h => by
      obtain ⟨n, hn, e⟩ := free_ren a h
      cases n with
      | zero => exact absurd e (by simp [up])
      | succ n => exact ⟨n, hn, Nat.succ.inj e⟩
  | ex a, f, m, h => by
      obtain ⟨n, hn, e⟩ := free_ren a h
      cases n with
      | zero => exact absurd e (by simp [up])
      | succ n => exact ⟨n, hn, Nat.succ.inj e⟩

theorem free_ren' : ∀ (a : IFml) {f : Nat → Nat} {n : Nat}, Free n a → Free (f n) (a.ren f)
  | atom _ _, _, _, h => List.mem_map_of_mem h
  | bot, _, _, h => h
  | and a b, _, _, h => h.imp (free_ren' a) (free_ren' b)
  | or a b, _, _, h => h.imp (free_ren' a) (free_ren' b)
  | imp a b, _, _, h => h.imp (free_ren' a) (free_ren' b)
  | all a, f, _, h => free_ren' a (f := up f) h
  | ex a, f, _, h => free_ren' a (f := up f) h

theorem bound : ∀ a : IFml, ∃ N, ∀ n, Free n a → n < N
  | atom p xs => by
      induction xs with
      | nil => exact ⟨0, fun _ h => nomatch h⟩
      | cons x xs ih =>
        obtain ⟨N, hN⟩ := ih
        refine ⟨N + x + 1, fun n h => ?_⟩
        cases h with
        | head => omega
        | tail _ h => have := hN n h; omega
  | bot => ⟨0, fun _ h => h.elim⟩
  | and a b => by
      obtain ⟨N, hN⟩ := bound a; obtain ⟨M, hM⟩ := bound b
      exact ⟨N + M, fun n h => h.elim (fun h => by have := hN n h; omega) fun h => by have := hM n h; omega⟩
  | or a b => by
      obtain ⟨N, hN⟩ := bound a; obtain ⟨M, hM⟩ := bound b
      exact ⟨N + M, fun n h => h.elim (fun h => by have := hN n h; omega) fun h => by have := hM n h; omega⟩
  | imp a b => by
      obtain ⟨N, hN⟩ := bound a; obtain ⟨M, hM⟩ := bound b
      exact ⟨N + M, fun n h => h.elim (fun h => by have := hN n h; omega) fun h => by have := hM n h; omega⟩
  | all a => by obtain ⟨N, hN⟩ := bound a; exact ⟨N, fun n h => by have := hN _ h; omega⟩
  | ex a => by obtain ⟨N, hN⟩ := bound a; exact ⟨N, fun n h => by have := hN _ h; omega⟩

theorem bound_list (G : List IFml) : ∃ N, ∀ a, a ∈ G → ∀ n, Free n a → n < N := by
  induction G with
  | nil => exact ⟨0, fun _ h => nomatch h⟩
  | cons a G ih =>
    obtain ⟨N, hN⟩ := ih; obtain ⟨M, hM⟩ := bound a
    refine ⟨N + M, fun b hb n h => ?_⟩
    cases hb with
    | head => have := hM n h; omega
    | tail _ hb => have := hN b hb n h; omega

theorem ren_ren : ∀ (a : IFml) (f h : Nat → Nat), (a.ren f).ren h = a.ren fun n => h (f n)
  | atom p xs, f, h => by simp only [ren, List.map_map]; rfl
  | bot, _, _ => rfl
  | and a b, f, h => by simp only [ren, ren_ren a, ren_ren b]
  | or a b, f, h => by simp only [ren, ren_ren a, ren_ren b]
  | imp a b, f, h => by simp only [ren, ren_ren a, ren_ren b]
  | all a, f, h => by simp only [ren, ren_ren a, up_comp]
  | ex a, f, h => by simp only [ren, ren_ren a, up_comp]

theorem ren_id : ∀ a : IFml, a.ren (fun n => n) = a
  | atom p xs => by simp [ren]
  | bot => rfl
  | and a b => by simp only [ren, ren_id a, ren_id b]
  | or a b => by simp only [ren, ren_id a, ren_id b]
  | imp a b => by simp only [ren, ren_id a, ren_id b]
  | all a => by simp only [ren, up_id, ren_id a]
  | ex a => by simp only [ren, up_id, ren_id a]

theorem ren_inst (a : IFml) (t : Nat) (f : Nat → Nat) :
    (a.ren (inst t)).ren f = (a.ren (up f)).ren (inst (f t)) := by
  rw [ren_ren, ren_ren]; congr 1; funext n; cases n <;> rfl

theorem ren_succ (a : IFml) (f : Nat → Nat) : (a.ren f).ren Nat.succ = (a.ren Nat.succ).ren (up f) := by
  rw [ren_ren, ren_ren]; rfl

theorem ren_up_inst (a : IFml) : (a.ren (up Nat.succ)).ren (inst 0) = a := by
  have h : (fun n => inst 0 (up Nat.succ n)) = fun n => n := by funext n; cases n <;> rfl
  rw [ren_ren, h, ren_id]

end IFml

open IFml

/-- Theorems of `QInt` are closed under renamings. -/
theorem qint_ren {a : IFml} (h : QInt a) : ∀ f, QInt (a.ren f) := by
  induction h with
  | extra h => exact h.elim
  | k a b => exact fun f => .k _ _
  | s a b c => exact fun f => .s _ _ _
  | andI a b => exact fun f => .andI _ _
  | andL a b => exact fun f => .andL _ _
  | andR a b => exact fun f => .andR _ _
  | orL a b => exact fun f => .orL _ _
  | orR a b => exact fun f => .orR _ _
  | orE a b c => exact fun f => .orE _ _ _
  | botE a => exact fun f => .botE _
  | allE a t =>
    intro f
    show QInt (.imp (.all (a.ren (up f))) ((a.ren (inst t)).ren f))
    rw [ren_inst]; exact .allE _ _
  | allD a b =>
    intro f
    show QInt (.imp (.all (.imp ((b.ren Nat.succ).ren (up f)) (a.ren (up f)))) _)
    rw [← ren_succ]; exact .allD _ _
  | exI a t =>
    intro f
    show QInt (.imp ((a.ren (inst t)).ren f) (.ex (a.ren (up f))))
    rw [ren_inst]; exact .exI _ _
  | exD a b =>
    intro f
    show QInt (.imp (.all (.imp (a.ren (up f)) ((b.ren Nat.succ).ren (up f)))) _)
    rw [← ren_succ]; exact .exD _ _
  | mp _ _ ih1 ih2 => exact fun f => .mp (ih1 f) (ih2 f)
  | gen _ ih => exact fun f => .gen (ih _)

/-! ## Derivations from hypotheses -/

/-- `IDer G a`: the formula `a` follows from the list `G` of hypotheses. -/
inductive IDer (G : List IFml) : IFml → Prop
  | hyp {a} : a ∈ G → IDer G a
  | thm {a} : QInt a → IDer G a
  | mp {a b} : IDer G (.imp a b) → IDer G a → IDer G b

namespace IDer

variable {G : List IFml} {a b c : IFml}

theorem intro (h : IDer (a :: G) b) : IDer G (.imp a b) := by
  induction h with
  | hyp h =>
    cases h with
    | head => exact .mp (.mp (.thm (.s a (.imp a a) a)) (.thm (.k a (.imp a a)))) (.thm (.k a a))
    | tail _ h => exact .mp (.thm (.k _ a)) (.hyp h)
  | thm h => exact .mp (.thm (.k _ a)) (.thm h)
  | mp _ _ ih1 ih2 => exact .mp (.mp (.thm (.s a _ _)) ih1) ih2

theorem closed (h : IDer [] a) : QInt a := by
  induction h with
  | hyp h => cases h
  | thm h => exact h
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2

theorem weak {G' : List IFml} (hs : ∀ x, x ∈ G → x ∈ G') (h : IDer G a) : IDer G' a := by
  induction h with
  | hyp h => exact .hyp (hs _ h)
  | thm h => exact .thm h
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2

theorem ren (h : IDer G a) (f : Nat → Nat) : IDer (G.map (IFml.ren f)) (a.ren f) := by
  induction h with
  | hyp h => exact .hyp (List.mem_map_of_mem h)
  | thm h => exact .thm (qint_ren h f)
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2

theorem gen : ∀ {G : List IFml} {a}, IDer (G.map (IFml.ren Nat.succ)) a → IDer G (.all a)
  | [], _, h => .thm (.gen h.closed)
  | g :: G, a, h => by
      have h2 : IDer G (.imp g (.all a)) := .mp (.thm (.allD a g)) (gen (G := G) (IDer.intro h))
      exact .mp (h2.weak fun x hx => .tail _ hx) (.hyp (.head _))

/-- Generalization over a variable that does not occur elsewhere. -/
theorem genFresh {v : Nat} (hG : ∀ x, x ∈ G → ¬ Free v x) (ha : ¬ Free v (.all a))
    (h : IDer G (a.ren (inst v))) : IDer G (.all a) := by
  let f : Nat → Nat := fun n => if n = v then 0 else n + 1
  have h' := h.ren f
  have e1 : G.map (IFml.ren f) = G.map (IFml.ren Nat.succ) :=
    List.map_congr_left fun x hx => ren_congr x fun n hn => by
      have : n ≠ v := fun e => hG x hx (e ▸ hn)
      simp [f, this]
  have e2 : (a.ren (inst v)).ren f = a := by
    rw [ren_ren]
    refine (ren_congr a fun n hn => ?_).trans (ren_id a)
    cases n with
    | zero => simp [inst, f]
    | succ n =>
      have : n ≠ v := fun e => ha (e ▸ hn)
      simp [inst, f, this]
  rw [e1, e2] at h'
  exact gen h'

/-- A witness for an existential hypothesis may be assumed, if it is new. -/
theorem exFresh {v : Nat} (hG : ∀ x, x ∈ G → ¬ Free v x) (ha : ¬ Free v (.ex a)) (hc : ¬ Free v c)
    (h : IDer (a.ren (inst v) :: G) c) : IDer G (.imp (.ex a) c) := by
  refine .mp (.thm (.exD a c)) (genFresh (v := v) hG ?_ ?_)
  · rintro (h | h)
    · exact ha h
    · obtain ⟨n, hn, e⟩ := free_ren c h
      exact hc (Nat.succ.inj e ▸ hn)
  · have e : (c.ren Nat.succ).ren (inst v) = c := by rw [ren_ren]; exact ren_id c
    show IDer G (.imp (a.ren (inst v)) ((c.ren Nat.succ).ren (inst v)))
    rw [e]; exact h.intro

end IDer

/-- The formula `a` follows from the set `S`. -/
def Cn (S : IFml → Prop) (a : IFml) : Prop := ∃ G, (∀ x, x ∈ G → S x) ∧ IDer G a

namespace Cn

variable {S S' : IFml → Prop} {a b c : IFml}

theorem hyp (h : S a) : Cn S a := ⟨[a], fun _ hx => by simpa using (List.mem_singleton.1 hx) ▸ h, .hyp (.head _)⟩

theorem thm (h : QInt a) : Cn S a := ⟨[], fun _ hx => (nomatch hx), .thm h⟩

theorem mp (h1 : Cn S (.imp a b)) (h2 : Cn S a) : Cn S b := by
  obtain ⟨G, hG, h1⟩ := h1; obtain ⟨H, hH, h2⟩ := h2
  exact ⟨G ++ H, fun x hx => (List.mem_append.1 hx).elim (hG x) (hH x),
    .mp (h1.weak fun x hx => List.mem_append_left _ hx) (h2.weak fun x hx => List.mem_append_right _ hx)⟩

theorem mono (h : Cn S a) (hs : ∀ x, S x → S' x) : Cn S' a :=
  h.imp fun _ h => ⟨fun x hx => hs x (h.1 x hx), h.2⟩

/-- Split off one element of the set. -/
theorem split (h : Cn (fun x => x = a ∨ S x) b) : ∃ G, (∀ x, x ∈ G → S x) ∧ IDer (a :: G) b := by
  classical
  obtain ⟨G, hG, h⟩ := h
  refine ⟨G.filter fun x => decide (x ≠ a), fun x hx => ?_, h.weak fun x hx => ?_⟩
  · have := List.mem_filter.1 hx
    exact (hG x this.1).resolve_left (by simpa using this.2)
  · by_cases e : x = a
    · exact e ▸ .head _
    · exact .tail _ (List.mem_filter.2 ⟨hx, by simpa using e⟩)

theorem intro (h : Cn (fun x => x = a ∨ S x) b) : Cn S (.imp a b) := by
  obtain ⟨G, hG, h⟩ := h.split; exact ⟨G, hG, h.intro⟩

end Cn

/-! ## All formulas in a sequence of lists -/

/-- The lists of length at most `k` with entries below `n`. -/
def vecs (n : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k + 1 => [] :: (List.range n).flatMap fun x => (vecs n k).map (x :: ·)

theorem mem_vecs {n : Nat} : ∀ {k : Nat} {xs : List Nat}, xs.length ≤ k → (∀ x, x ∈ xs → x < n) →
    xs ∈ vecs n k
  | 0, [], _, _ => .head _
  | 0, _ :: _, h, _ => absurd h (by simp)
  | _ + 1, [], _, _ => .head _
  | k + 1, x :: xs, h, hx => by
      refine .tail _ (List.mem_flatMap.2 ⟨x, List.mem_range.2 (hx x (.head _)), List.mem_map.2 ⟨xs, ?_, rfl⟩⟩)
      exact mem_vecs (Nat.le_of_succ_le_succ h) fun y hy => hx y (.tail _ hy)

/-- Finite lists that together contain all formulas. -/
def stage : Nat → List IFml
  | 0 => [.bot]
  | n + 1 => stage n
      ++ ((List.range n).flatMap fun p => (vecs n n).map (.atom p))
      ++ ((stage n).flatMap fun a => (stage n).flatMap fun b => [.and a b, .or a b, .imp a b])
      ++ ((stage n).flatMap fun a => [.all a, .ex a])

theorem stage_mono {n m : Nat} (h : n ≤ m) {a : IFml} (ha : a ∈ stage n) : a ∈ stage m := by
  induction h with
  | refl => exact ha
  | step _ ih => simp only [stage, List.mem_append]; exact .inl (.inl (.inl ih))

theorem mem_stage : ∀ a : IFml, ∃ n, a ∈ stage n
  | .atom p xs => by
      obtain ⟨N, hN⟩ := bound (.atom p xs)
      refine ⟨N + p + xs.length + 1 + 1, ?_⟩
      simp only [stage, List.mem_append]
      refine .inl (.inl (.inr (List.mem_flatMap.2 ⟨p, List.mem_range.2 (by omega), List.mem_map.2 ⟨xs, ?_, rfl⟩⟩)))
      exact mem_vecs (by omega) fun x hx => by have := hN x hx; omega
  | .bot => ⟨0, .head _⟩
  | .and a b => by
      obtain ⟨n, hn⟩ := mem_stage a; obtain ⟨m, hm⟩ := mem_stage b
      refine ⟨n + m + 1, ?_⟩
      simp only [stage, List.mem_append]
      exact .inl (.inr (List.mem_flatMap.2 ⟨a, stage_mono (by omega) hn, List.mem_flatMap.2 ⟨b, stage_mono (by omega) hm, by simp⟩⟩))
  | .or a b => by
      obtain ⟨n, hn⟩ := mem_stage a; obtain ⟨m, hm⟩ := mem_stage b
      refine ⟨n + m + 1, ?_⟩
      simp only [stage, List.mem_append]
      exact .inl (.inr (List.mem_flatMap.2 ⟨a, stage_mono (by omega) hn, List.mem_flatMap.2 ⟨b, stage_mono (by omega) hm, by simp⟩⟩))
  | .imp a b => by
      obtain ⟨n, hn⟩ := mem_stage a; obtain ⟨m, hm⟩ := mem_stage b
      refine ⟨n + m + 1, ?_⟩
      simp only [stage, List.mem_append]
      exact .inl (.inr (List.mem_flatMap.2 ⟨a, stage_mono (by omega) hn, List.mem_flatMap.2 ⟨b, stage_mono (by omega) hm, by simp⟩⟩))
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

/-! ## The construction -/

section Prime

variable (S : IFml → Prop) (c : IFml)

/-- `S` and the list `L` together do not derive `c`. -/
def Con (L : List IFml) : Prop := ¬ Cn (fun x => x ∈ L ∨ S x) c

variable {S c}

theorem Con.sub {L L' : List IFml} (h : Con S c L') (hs : ∀ x, x ∈ L → x ∈ L') : Con S c L :=
  fun h' => h (h'.mono fun x hx => hx.imp (hs x) id)

/-- One step: decide the formula `a`, and add a witness if needed. -/
theorem step (hS : ∀ x, S x → ∀ k, ¬ Free (2 * k + 1) x) (L : List IFml) (a : IFml) (hL : Con S c L) :
    ∃ L', Con S c L' ∧ (∀ x, x ∈ L → x ∈ L') ∧ (Con S c (a :: L) → a ∈ L' ∧
      ∀ b, a = .ex b → ∃ k, b.ren (inst (2 * k + 1)) ∈ L') := by
  by_cases h : Con S c (a :: L)
  · by_cases e : ∃ b, a = .ex b
    · obtain ⟨b, rfl⟩ := e
      obtain ⟨N, hN⟩ := bound_list (c :: .ex b :: L)
      have fr : ∀ x, x ∈ c :: .ex b :: L → ¬ Free (2 * N + 1) x := fun x hx hf => by
        have := hN x hx _ hf; omega
      refine ⟨b.ren (inst (2 * N + 1)) :: .ex b :: L, fun h' => h ?_,
        fun x hx => .tail _ (.tail _ hx), fun _ => ⟨.tail _ (.head _), fun b' e => ?_⟩⟩
      · have h1 : Cn (fun x => x = b.ren (inst (2 * N + 1)) ∨ (x ∈ .ex b :: L ∨ S x)) c :=
          h'.mono fun x hx => by
            rcases hx with hx | hx
            · cases hx with
              | head => exact .inl rfl
              | tail _ hx => exact .inr (.inl hx)
            · exact .inr (.inr hx)
        obtain ⟨G, hG, h2⟩ := h1.split
        refine .mp ⟨G, hG, IDer.exFresh (v := 2 * N + 1) (fun x hx => ?_) (fr _ (.tail _ (.head _))) (fr _ (.head _)) h2⟩
          (.hyp (.inl (.head _)))
        exact (hG x hx).elim (fun h => fr x (.tail _ h)) fun h => hS x h N
      · cases e; exact ⟨N, .head _⟩
    · exact ⟨a :: L, h, fun x hx => .tail _ hx, fun _ => ⟨.head _, fun b eb => absurd ⟨b, eb⟩ e⟩⟩
  · exact ⟨L, hL, fun _ hx => hx, fun h' => absurd h' h⟩

/-- Decide all formulas of a list. -/
theorem steps (hS : ∀ x, S x → ∀ k, ¬ Free (2 * k + 1) x) : ∀ (as L : List IFml), Con S c L →
    ∃ L', Con S c L' ∧ (∀ x, x ∈ L → x ∈ L') ∧ ∀ a, a ∈ as → Con S c (a :: L') → a ∈ L' ∧
      ∀ b, a = .ex b → ∃ k, b.ren (inst (2 * k + 1)) ∈ L'
  | [], L, hL => ⟨L, hL, fun _ hx => hx, fun _ h => nomatch h⟩
  | a :: as, L, hL => by
      obtain ⟨L1, h1, s1, d1⟩ := step hS L a hL
      obtain ⟨L2, h2, s2, d2⟩ := steps hS as L1 h1
      refine ⟨L2, h2, fun x hx => s2 x (s1 x hx), fun a' ha' hc => ?_⟩
      cases ha' with
      | head =>
        obtain ⟨h3, h4⟩ := d1 (hc.sub fun x hx => by
          cases hx with
          | head => exact .head _
          | tail _ hx => exact .tail _ (s2 x (s1 x hx)))
        exact ⟨s2 _ h3, fun b e => (h4 b e).imp fun _ h => s2 _ h⟩
      | tail _ ha' => exact d2 a' ha' hc

/-- **Prime extensions.** If `S` does not derive `c`, and the odd variables do not occur in `S`,
then there is a deductively closed prime set that contains `S`, but not `c`, and contains a
witness for each of its existential formulas. -/
theorem exists_prime (hS : ∀ x, S x → ∀ k, ¬ Free (2 * k + 1) x) (L0 : List IFml) (h0 : Con S c L0) :
    ∃ P : IFml → Prop, (∀ x, S x → P x) ∧ (∀ x, x ∈ L0 → P x) ∧ ¬ P c ∧ (∀ a, Cn P a → P a) ∧
      (∀ a b, P (.or a b) → P a ∨ P b) ∧ ∀ b, P (.ex b) → ∃ k, P (b.ren (inst (2 * k + 1))) := by
  classical
  let next : (n : Nat) → {L // Con S c L} → {L // Con S c L} := fun n L =>
    ⟨(steps hS (stage n) L.1 L.2).choose, (steps hS (stage n) L.1 L.2).choose_spec.1⟩
  let seq : Nat → {L // Con S c L} := fun n => Nat.rec ⟨L0, h0⟩ (fun n L => next n L) n
  have hsub : ∀ n x, x ∈ (seq n).1 → x ∈ (seq (n + 1)).1 := fun n =>
    (steps hS (stage n) (seq n).1 (seq n).2).choose_spec.2.1
  have hdec : ∀ n a, a ∈ stage n → Con S c (a :: (seq (n + 1)).1) → a ∈ (seq (n + 1)).1 ∧
      ∀ b, a = .ex b → ∃ k, b.ren (inst (2 * k + 1)) ∈ (seq (n + 1)).1 := fun n =>
    (steps hS (stage n) (seq n).1 (seq n).2).choose_spec.2.2
  have hmono : ∀ {n m}, n ≤ m → ∀ x, x ∈ (seq n).1 → x ∈ (seq m).1 := fun {n m} h => by
    induction h with
    | refl => exact fun _ h => h
    | step _ ih => exact fun x hx => hsub _ x (ih x hx)
  let P : IFml → Prop := fun x => ∃ n, x ∈ (seq n).1 ∨ S x
  -- Whatever follows from `P` follows from some stage.
  have hfin : ∀ a, Cn P a → ∃ n, Cn (fun x => x ∈ (seq n).1 ∨ S x) a := by
    rintro a ⟨G, hG, h⟩
    have : ∃ n, ∀ x, x ∈ G → x ∈ (seq n).1 ∨ S x := by
      clear h
      induction G with
      | nil => exact ⟨0, fun _ h => nomatch h⟩
      | cons g G ih =>
        obtain ⟨n, hn⟩ := ih fun x hx => hG x (.tail _ hx)
        obtain ⟨m, hm⟩ := hG g (.head _)
        refine ⟨n + m, fun x hx => ?_⟩
        cases hx with
        | head => exact hm.imp_left (hmono (by omega) _)
        | tail _ hx => exact (hn x hx).imp_left (hmono (by omega) _)
    exact this.imp fun n hn => ⟨G, hn, h⟩
  have hc : ¬ Cn P c := fun h => (hfin c h).elim fun n hn => (seq n).2 hn
  -- A formula outside `P` derives `c` together with `P`.
  have hout : ∀ a, ¬ P a → Cn P (.imp a c) := by
    intro a ha
    obtain ⟨n, hn⟩ := mem_stage a
    have : ¬ Con S c (a :: (seq (n + 1)).1) := fun h => ha ⟨n + 1, .inl (hdec n a hn h).1⟩
    refine Cn.intro ((Classical.not_not.1 this).mono fun x hx => ?_)
    rcases hx with hx | hx
    · cases hx with
      | head => exact .inl rfl
      | tail _ hx => exact .inr ⟨n + 1, .inl hx⟩
    · exact .inr ⟨0, .inr hx⟩
  refine ⟨P, fun x hx => ⟨0, .inr hx⟩, fun x hx => ⟨0, .inl hx⟩, fun h => hc (.hyp h), ?_, ?_, ?_⟩
  · exact fun a ha => Classical.not_not.1 fun hn => hc (.mp (hout a hn) ha)
  · intro a b hab
    refine Classical.not_not.1 fun hn => hc ?_
    have ha := hout a fun h => hn (.inl h)
    have hb := hout b fun h => hn (.inr h)
    exact .mp (.mp (.mp (.thm (.orE a b c)) ha) hb) (.hyp hab)
  · intro b hb
    obtain ⟨n, hn⟩ := mem_stage (.ex b)
    have hcon : Con S c (.ex b :: (seq (n + 1)).1) := fun h => hc (h.mono fun x hx => by
      rcases hx with hx | hx
      · cases hx with
        | head => exact hb
        | tail _ hx => exact ⟨n + 1, .inl hx⟩
      · exact ⟨0, .inr hx⟩)
    obtain ⟨k, hk⟩ := (hdec n _ hn hcon).2 b rfl
    exact ⟨k, n + 1, .inl hk⟩

end Prime

end QGrzCompanion
