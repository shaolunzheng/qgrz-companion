import QGrzCompanion.Canonical

/-!
# An infinite ascending chain of modal companions

For `n ≥ 1` consider the axiom `□∀x₁…∀xₙ◇□a → ◇∀x₁…∀xₙ a`. The case `n = 1` is the axiom of
`QLKur`. Let `QLKurN n` be `QS4` with these axioms for all blocks of at most `n` quantifiers.

* All these logics are modal companions of `QInt`, and so is their union (`qlkurN_companion`,
  `qlkurAll_companion`). This is proved as for `QLKur`.
* `QLKurN n` does not prove the axiom for `n + 1` (`not_qlkurN_succ`). So the logics form a
  strictly ascending chain, and none of them is a maximal modal companion.
-/

namespace QGrzCompanion

/-- `∀x₁ … ∀xₙ a` -/
def alls : Nat → MFml → MFml
  | 0, a => a
  | n + 1, a => .all (alls n a)

/-- The axiom `□∀x₁…∀xₙ◇□a → ◇∀x₁…∀xₙ a`. -/
def lkurN (n : Nat) (a : MFml) : MFml :=
  .imp (.box (alls n (.neg (.box (.neg (.box a)))))) (.neg (.box (.neg (alls n a))))

/-- `QS4` with the axioms for blocks of at most `n` quantifiers. -/
def QLKurN (n : Nat) : MFml → Prop := MPrf fun b => ∃ k a, k ≤ n ∧ b = lkurN k a

/-- `QS4` with the axioms for all blocks of quantifiers. -/
def QLKurAll : MFml → Prop := MPrf fun b => ∃ k a, b = lkurN k a

/-- Put the elements of a list for the first variables. -/
def consL {α : Type} : List α → (Nat → α) → Nat → α
  | [], g => g
  | d :: l, g => consL l (cons d g)

/-! ## Enumerating tuples -/

/-- Every number stands for a list of length `n`. -/
def tup : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, k => (unp k).1 :: tup n (unp k).2

theorem tup_surj : ∀ l : List Nat, ∃ k, tup l.length k = l
  | [] => ⟨0, rfl⟩
  | a :: l => by
      obtain ⟨k, hk⟩ := tup_surj l
      obtain ⟨m, hm⟩ := unp_surj a k
      exact ⟨m, by simp [tup, hm, hk]⟩

/-! ## Limits of chains

The following argument is used for two different models. -/

/-- Worlds with countable domains, ordered by `Le`, such that every ascending chain of good
worlds has a good upper bound without new individuals. -/
structure Limits (W : Type) where
  Le : W → W → Prop
  refl : ∀ w, Le w w
  trans : ∀ {u v w}, Le u v → Le v w → Le u w
  D : W → U → Prop
  mono : ∀ {u v x}, Le u v → D u x → D v x
  enum : W → Nat → U
  enum_iff : ∀ w x, D w x ↔ ∃ n, enum w n = x
  good : W → Prop
  sup : ∀ c : Nat → W, (∀ i, good (c i)) → (∀ i, Le (c i) (c (i + 1))) →
    ∃ s, good s ∧ (∀ i, Le (c i) s) ∧ ∀ x, D s x → ∃ i, D (c i) x

/-- Suppose that every `n`-tuple of individuals can get the property `K` for ever. Then above
every good world there is a good world in which all `n`-tuples have this property. -/
theorem Limits.point {W : Type} (L : Limits W) {n : Nat} {K : List U → W → Prop}
    (up : ∀ {l u v}, L.Le u v → K l u → K l v)
    (step : ∀ v, L.good v → ∀ l : List U, l.length = n → (∀ x, x ∈ l → L.D v x) →
      ∃ u, L.good u ∧ L.Le v u ∧ K l u) (w : W) (hw : L.good w) :
    ∃ s, L.good s ∧ L.Le w s ∧ ∀ l : List U, l.length = n → (∀ x, x ∈ l → L.D s x) → K l s := by
  have mono : ∀ (c : Nat → W), (∀ i, L.Le (c i) (c (i + 1))) → ∀ {i j}, i ≤ j → L.Le (c i) (c j) :=
    fun c hc i j h => by
      induction h with
      | refl => exact L.refl _
      | step _ ih => exact L.trans ih (hc _)
  -- First all tuples of a given world.
  have h1 : ∀ v : {v // L.good v}, ∃ v' : {v // L.good v}, L.Le v.1 v'.1 ∧
      ∀ l : List U, l.length = n → (∀ x, x ∈ l → L.D v.1 x) → K l v'.1 := by
    rintro ⟨v, hv⟩
    have hs : ∀ (k : Nat) (u : {u // L.good u ∧ L.Le v u}), ∃ u' : {u // L.good u ∧ L.Le v u},
        L.Le u.1 u'.1 ∧ K ((tup n k).map (L.enum v)) u'.1 := fun k u => by
      have len : ∀ n k, (tup n k).length = n := fun n => by
        induction n with
        | zero => exact fun _ => rfl
        | succ n ih => exact fun k => by simp [tup, ih]
      obtain ⟨u', h1, h2, h3⟩ := step u.1 u.2.1 ((tup n k).map (L.enum v)) (by simp [len]) fun x hx => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
        exact L.mono u.2.2 ((L.enum_iff v _).2 ⟨i, rfl⟩)
      exact ⟨⟨u', h1, L.trans u.2.2 h2⟩, h2, h3⟩
    let c : Nat → {u // L.good u ∧ L.Le v u} :=
      fun n => Nat.rec ⟨v, hv, L.refl v⟩ (fun n u => (hs n u).choose) n
    have hc : ∀ i, L.Le (c i).1 (c (i + 1)).1 := fun i => (hs i (c i)).choose_spec.1
    have hK : ∀ i, K ((tup n i).map (L.enum v)) (c (i + 1)).1 := fun i => (hs i (c i)).choose_spec.2
    obtain ⟨s, h1, h2, _⟩ := L.sup (fun i => (c i).1) (fun i => (c i).2.1) hc
    refine ⟨⟨s, h1⟩, h2 0, fun l hl hD => ?_⟩
    -- The list `l` is a list of values of the enumeration.
    have : ∃ m : List Nat, m.map (L.enum v) = l := by
      clear hl
      induction l with
      | nil => exact ⟨[], rfl⟩
      | cons x l ih =>
        obtain ⟨m, hm⟩ := ih fun y hy => hD y (.tail _ hy)
        obtain ⟨i, hi⟩ := (L.enum_iff v x).1 (hD x (.head _))
        exact ⟨i :: m, by simp [hm, hi]⟩
    obtain ⟨m, rfl⟩ := this
    obtain ⟨k, hk⟩ := tup_surj m
    have hm : m.length = n := by simpa using hl
    rw [hm] at hk
    have := hK k
    rw [hk] at this
    exact up (h2 (k + 1)) this
  -- Repeat this, and take the limit.
  let c : Nat → {v // L.good v} := fun n => Nat.rec ⟨w, hw⟩ (fun _ v => (h1 v).choose) n
  have hc : ∀ i, L.Le (c i).1 (c (i + 1)).1 := fun i => (h1 (c i)).choose_spec.1
  obtain ⟨s, hs, h2, h3⟩ := L.sup (fun i => (c i).1) (fun i => (c i).2) hc
  refine ⟨s, hs, h2 0, fun l hl hD => ?_⟩
  -- All elements of `l` lie in a common world of the chain.
  have : ∃ i, ∀ x, x ∈ l → L.D (c i).1 x := by
    clear hl
    induction l with
    | nil => exact ⟨0, fun _ h => nomatch h⟩
    | cons x l ih =>
      obtain ⟨i, hi⟩ := ih fun y hy => hD y (.tail _ hy)
      obtain ⟨j, hj⟩ := h3 x (hD x (.head _))
      refine ⟨i + j, fun y hy => ?_⟩
      cases hy with
      | head => exact L.mono (mono (fun i => (c i).1) hc (Nat.le_add_left j i)) hj
      | tail _ hy => exact L.mono (mono (fun i => (c i).1) hc (Nat.le_add_right i j)) (hi y hy)
  obtain ⟨i, hi⟩ := this
  exact up (h2 (i + 1)) ((h1 (c i)).choose_spec.2 l hl hi)

/-! ## The canonical model -/

namespace World

theorem sat_alls : ∀ (n : Nat) (a : MFml) (w : World) (g : Nat → U),
    Sat (alls n a) w g ↔ ∀ l : List U, l.length = n → (∀ x, x ∈ l → w.D x) → Sat a w (consL l g)
  | 0, a, w, g => ⟨fun h l hl _ => by cases l with
      | nil => exact h
      | cons => simp at hl, fun h => h [] rfl fun _ h => nomatch h⟩
  | n + 1, a, w, g => by
      constructor
      · intro h l hl hD
        cases l with
        | nil => simp at hl
        | cons d l => exact (sat_alls n a w _).1 (h d (hD d (.head _))) l (by simpa using hl) fun x hx => hD x (.tail _ hx)
      · intro h d hd
        refine (sat_alls n a w _).2 fun l hl hD => h (d :: l) (by simp [hl]) fun x hx => ?_
        cases hx with
        | head => exact hd
        | tail _ hx => exact hD x hx

/-- The canonical model has limits. Good worlds are those above a given one. -/
def limits (w : World) : Limits World where
  Le := Le
  refl := Le.refl
  trans := Le.trans
  D := D
  mono h hx := h.dom _ hx
  enum := enum
  enum_iff := enum_iff
  good := Le w
  sup c h0 hc := ⟨union c hc, (h0 0).trans (le_union c hc 0), le_union c hc, fun _ h => mem_union h⟩

/-- The new axioms are true everywhere in the canonical model. -/
theorem sat_lkurN (n : Nat) (a : MFml) (w : World) (g : Nat → U) : Sat (lkurN n a) w g := by
  intro h
  obtain ⟨s, hs, _, h1⟩ := (limits w).point (n := n) (K := fun l v => Sat (.box a) v (consL l g))
    (fun huv h u hu => h u (Le.trans huv hu))
    (fun v hv l hl hD => by
      obtain ⟨u, hu, h1⟩ := sat_dia.1 ((sat_alls n _ v g).1 (h v hv) l hl hD)
      exact ⟨u, Le.trans hv hu, hu, h1⟩) w (Le.refl w)
  exact sat_dia.2 ⟨s, hs, (sat_alls n a s g).2 fun l hl hD => h1 l hl hD s (Le.refl s)⟩

end World

/-- The union of all these logics is a modal companion of `QInt`. -/
theorem qlkurAll_companion : IsModalCompanion QLKurAll QInt := fun a =>
  ⟨fun h => (qs4_of_qint h).mono fun _ h => h.elim, fun h => World.complete fun w g hg =>
    (World.sat_T a w g hg).1 (World.sat_of_prf
      (by rintro _ ⟨k, b, rfl⟩ w g _; exact World.sat_lkurN k b w g) h w g hg)⟩

/-- All these logics are modal companions of `QInt`. -/
theorem qlkurN_companion (n : Nat) : IsModalCompanion (QLKurN n) QInt := fun a =>
  ⟨fun h => (qs4_of_qint h).mono fun _ h => h.elim,
    fun h => (qlkurAll_companion a).2 (h.mono fun _ ⟨k, b, _, e⟩ => ⟨k, b, e⟩)⟩

/-! ## A model that separates the logics

The worlds are pairs of a countable domain `D` and a relation with `n + 1` places on it, such
that at least one tuple is missing. -/

/-- The worlds of the model. -/
structure Rw (n : Nat) where
  D : U → Prop
  Q : List U → Prop
  enum : Nat → U
  enum_iff : ∀ u, D u ↔ ∃ k, enum k = u
  dom : ∀ l, Q l → ∀ x, x ∈ l → D x
  miss : ∃ l : List U, l.length = n + 1 ∧ (∀ x, x ∈ l → D x) ∧ ¬ Q l

namespace Rw

variable {n : Nat}

structure Le (w v : Rw n) : Prop where
  dom : ∀ u, w.D u → v.D u
  rel : ∀ l, w.Q l → v.Q l

theorem Le.refl (w : Rw n) : Le w w := ⟨fun _ h => h, fun _ h => h⟩

theorem Le.trans {u v w : Rw n} (h1 : Le u v) (h2 : Le v w) : Le u w :=
  ⟨fun x hx => h2.dom x (h1.dom x hx), fun l hl => h2.rel l (h1.rel l hl)⟩

/-- All values of the assignment are individuals of the world. -/
def Good (w : Rw n) (g : Nat → U) : Prop := ∀ i, w.D (g i)

theorem Good.cons {w : Rw n} {g : Nat → U} (hg : w.Good g) {d : U} (hd : w.D d) : w.Good (cons d g) :=
  fun i => by cases i with
  | zero => exact hd
  | succ i => exact hg i

theorem Good.consL {w : Rw n} : ∀ (l : List U) {g : Nat → U}, w.Good g → (∀ x, x ∈ l → w.D x) →
    w.Good (consL l g)
  | [], _, hg, _ => hg
  | d :: l, _, hg, h => Good.consL l (hg.cons (h d (.head _))) fun x hx => h x (.tail _ hx)

/-- Truth at a world. The letter `0` stands for the relation, all other atoms are false. -/
def Sat : MFml → Rw n → (Nat → U) → Prop
  | .atom p xs, w, g => p = 0 ∧ w.Q (xs.map g)
  | .bot, _, _ => False
  | .and a b, w, g => Sat a w g ∧ Sat b w g
  | .or a b, w, g => Sat a w g ∨ Sat b w g
  | .imp a b, w, g => Sat a w g → Sat b w g
  | .all a, w, g => ∀ d, w.D d → Sat a w (cons d g)
  | .ex a, w, g => ∃ d, w.D d ∧ Sat a w (cons d g)
  | .box a, w, g => ∀ v, Le w v → Sat a v g

theorem sat_ren : ∀ (a : MFml) (f : Nat → Nat) (w : Rw n) (g : Nat → U),
    Sat (a.ren f) w g ↔ Sat a w fun i => g (f i)
  | .atom p xs, f, w, g => by simp only [MFml.ren, Sat, List.map_map]; exact Iff.rfl
  | .bot, _, _, _ => Iff.rfl
  | .and a b, f, w, g => and_congr (sat_ren a f w g) (sat_ren b f w g)
  | .or a b, f, w, g => or_congr (sat_ren a f w g) (sat_ren b f w g)
  | .imp a b, f, w, g => imp_congr (sat_ren a f w g) (sat_ren b f w g)
  | .all a, f, w, g => by
      refine forall_congr' fun d => imp_congr Iff.rfl ?_
      have := sat_ren a (up f) w (cons d g)
      rwa [cons_up] at this
  | .ex a, f, w, g => by
      refine exists_congr fun d => and_congr Iff.rfl ?_
      have := sat_ren a (up f) w (cons d g)
      rwa [cons_up] at this
  | .box a, f, w, g => forall_congr' fun v => imp_congr Iff.rfl (sat_ren a f v g)

/-- **Soundness.** -/
theorem sat_of_prf {Ax : MFml → Prop} (hAx : ∀ a, Ax a → ∀ (w : Rw n) g, Good w g → Sat a w g)
    {a : MFml} (h : MPrf Ax a) : ∀ (w : Rw n) g, Good w g → Sat a w g := by
  induction h with
  | extra h => exact hAx _ h
  | k a b => exact fun _ _ _ ha _ => ha
  | s a b c => exact fun _ _ _ h1 h2 ha => h1 ha (h2 ha)
  | andI a b => exact fun _ _ _ ha hb => ⟨ha, hb⟩
  | andL a b => exact fun _ _ _ h => h.1
  | andR a b => exact fun _ _ _ h => h.2
  | orL a b => exact fun _ _ _ h => .inl h
  | orR a b => exact fun _ _ _ h => .inr h
  | orE a b c => exact fun _ _ _ h1 h2 h => h.elim h1 h2
  | dne a => exact fun _ _ _ h => Classical.not_not.1 h
  | allE a t => intro w g hg h; rw [sat_ren, cons_inst]; exact h _ (hg t)
  | allD a b => exact fun w g _ h hb d hd => h d hd ((sat_ren b Nat.succ w _).2 hb)
  | exI a t => intro w g hg h; rw [sat_ren, cons_inst] at h; exact ⟨_, hg t, h⟩
  | exD a b => exact fun w g _ h ⟨d, hd, ha⟩ => (sat_ren b Nat.succ w _).1 (h d hd ha)
  | boxK a b => exact fun _ _ _ h1 h2 v hv => h1 v hv (h2 v hv)
  | boxT a => exact fun w _ _ h => h w (Le.refl w)
  | box4 a => exact fun _ _ _ h v hv u hu => h u (hv.trans hu)
  | mp _ _ ih1 ih2 => exact fun w g hg => ih1 w g hg (ih2 w g hg)
  | gen _ ih => exact fun w g hg d hd => ih w _ (hg.cons hd)
  | nec _ ih => exact fun w g hg v hv => ih v g fun i => hv.dom _ (hg i)

theorem sat_dia {a : MFml} {w : Rw n} {g : Nat → U} :
    Sat (.neg (.box (.neg a))) w g ↔ ∃ v, Le w v ∧ Sat a v g :=
  ⟨fun h => Classical.not_not.1 fun hn => h fun v hv ha => hn ⟨v, hv, ha⟩,
    fun ⟨v, hv, ha⟩ h => h v hv ha⟩

theorem sat_alls : ∀ (k : Nat) (a : MFml) (w : Rw n) (g : Nat → U),
    Sat (alls k a) w g ↔ ∀ l : List U, l.length = k → (∀ x, x ∈ l → w.D x) → Sat a w (consL l g)
  | 0, a, w, g => ⟨fun h l hl _ => by cases l with
      | nil => exact h
      | cons => simp at hl, fun h => h [] rfl fun _ h => nomatch h⟩
  | k + 1, a, w, g => by
      constructor
      · intro h l hl hD
        cases l with
        | nil => simp at hl
        | cons d l => exact (sat_alls k a w _).1 (h d (hD d (.head _))) l (by simpa using hl) fun x hx => hD x (.tail _ hx)
      · intro h d hd
        refine (sat_alls k a w _).2 fun l hl hD => h (d :: l) (by simp [hl]) fun x hx => ?_
        cases hx with
        | head => exact hd
        | tail _ hx => exact hD x hx

/-! ### Exchanging two individuals -/

open Classical in
/-- Exchange `p` and `z`. -/
noncomputable def sw (p z x : U) : U := if x = p then z else if x = z then p else x

theorem sw_sw (p z x : U) : sw p z (sw p z x) = x := by
  unfold sw
  by_cases h1 : x = p
  · by_cases h2 : z = p <;> simp [h1, h2]
  · by_cases h2 : x = z
    · simp [h2]
    · simp [h1, h2]

theorem sw_map (p z : U) (l : List U) : (l.map (sw p z)).map (sw p z) = l := by
  rw [List.map_map]
  exact (List.map_congr_left fun x _ => sw_sw p z x).trans (List.map_id l)

/-- The image of a world. -/
noncomputable def swap (p z : U) (w : Rw n) : Rw n where
  D u := w.D (sw p z u)
  Q l := w.Q (l.map (sw p z))
  enum k := sw p z (w.enum k)
  enum_iff u := by
    refine (w.enum_iff _).trans (exists_congr fun k => ⟨fun h => ?_, fun h => ?_⟩)
    · rw [h, sw_sw]
    · rw [← h, sw_sw]
  dom l hl x hx := w.dom _ hl _ (List.mem_map_of_mem hx)
  miss := by
    obtain ⟨l, h1, h2, h3⟩ := w.miss
    refine ⟨l.map (sw p z), by simp [h1], fun x hx => ?_, by rwa [sw_map]⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    rw [sw_sw]; exact h2 y hy

theorem swap_le {p z : U} {w v : Rw n} (h : Le w v) : Le (swap p z w) (swap p z v) :=
  ⟨fun _ hu => h.dom _ hu, fun _ hl => h.rel _ hl⟩

theorem swap_swap (p z : U) (w : Rw n) : swap p z (swap p z w) = w := by
  cases w
  simp only [swap, sw_sw, sw_map]

/-- An exchange does not change truth. -/
theorem sat_swap (p z : U) : ∀ (a : MFml) (w : Rw n) (g : Nat → U),
    Sat a w g ↔ Sat a (swap p z w) fun i => sw p z (g i)
  | .atom q xs, w, g => by
      show q = 0 ∧ w.Q (xs.map g) ↔ q = 0 ∧ w.Q ((xs.map fun i => sw p z (g i)).map (sw p z))
      have : (xs.map fun i => sw p z (g i)).map (sw p z) = xs.map g := by
        rw [List.map_map]; exact List.map_congr_left fun i _ => sw_sw p z (g i)
      rw [this]
  | .bot, _, _ => Iff.rfl
  | .and a b, w, g => and_congr (sat_swap p z a w g) (sat_swap p z b w g)
  | .or a b, w, g => or_congr (sat_swap p z a w g) (sat_swap p z b w g)
  | .imp a b, w, g => imp_congr (sat_swap p z a w g) (sat_swap p z b w g)
  | .all a, w, g => by
      have e : ∀ d, (fun i => sw p z (cons d g i)) = cons (sw p z d) fun i => sw p z (g i) :=
        fun d => by funext i; cases i <;> rfl
      constructor
      · intro h d hd
        have := (sat_swap p z a w _).1 (h (sw p z d) hd)
        rwa [e, sw_sw] at this
      · intro h d hd
        refine (sat_swap p z a w _).2 ?_
        rw [e]; exact h _ (show w.D (sw p z (sw p z d)) by rwa [sw_sw])
  | .ex a, w, g => by
      have e : ∀ d, (fun i => sw p z (cons d g i)) = cons (sw p z d) fun i => sw p z (g i) :=
        fun d => by funext i; cases i <;> rfl
      constructor
      · rintro ⟨d, hd, h⟩
        have := (sat_swap p z a w _).1 h
        rw [e] at this
        exact ⟨_, show w.D (sw p z (sw p z d)) by rwa [sw_sw], this⟩
      · rintro ⟨d, hd, h⟩
        refine ⟨sw p z d, hd, (sat_swap p z a w _).2 ?_⟩
        rwa [e, sw_sw]
  | .box a, w, g => by
      constructor
      · intro h v hv
        have h1 : Le w (swap p z v) := by have := swap_le (p := p) (z := z) hv; rwa [swap_swap] at this
        have := (sat_swap p z a _ g).1 (h _ h1)
        rwa [swap_swap] at this
      · intro h v hv
        exact (sat_swap p z a v g).2 (h _ (swap_le hv))


/-! ### New individuals -/

/-- For a list of individuals there are infinitely many others: `fr f k` for all `k`. -/
def fr (f : Nat → U) (k : Nat) : U := fun n => f n n + 1 + if n = 0 then k else 0

theorem fr_ne (f : Nat → U) (k n : Nat) : f n ≠ fr f k := fun h => by
  have := congrFun h n
  simp only [fr] at this
  omega

theorem fr_inj (f : Nat → U) {k l : Nat} (h : fr f k = fr f l) : k = l := by
  have := congrFun h 0
  simp only [fr, ite_true] at this
  omega

theorem fr_not_mem (w : Rw n) (k : Nat) : ¬ w.D (fr w.enum k) := fun h => by
  obtain ⟨i, hi⟩ := (w.enum_iff _).1 h
  exact fr_ne _ _ _ hi

theorem enum_mem (w : Rw n) (k : Nat) : w.D (w.enum k) := (w.enum_iff _).2 ⟨k, rfl⟩

open Classical in
/-- A longer list without repetitions has an element outside of a shorter list. -/
theorem exists_not_mem {α : Type} : ∀ (m l : List α), m.Nodup → l.length < m.length → ∃ x, x ∈ m ∧ x ∉ l
  | [], _, _, h => by simp at h
  | x :: m, l, hm, h => by
      by_cases hx : x ∈ l
      · obtain ⟨hx', hm'⟩ := List.nodup_cons.1 hm
        have hl : (l.erase x).length < m.length := by
          have := List.length_erase_of_mem hx
          have := List.length_pos_of_mem hx
          simp only [List.length_cons] at h
          omega
        obtain ⟨y, hy, hy'⟩ := exists_not_mem m (l.erase x) hm' hl
        refine ⟨y, .tail _ hy, fun hyl => hy' ?_⟩
        refine (List.mem_erase_of_ne ?_).2 hyl
        rintro rfl
        exact hx' hy
      · exact ⟨x, .head _, hx⟩

theorem sw_of_ne {p z x : U} (h1 : x ≠ p) (h2 : x ≠ z) : sw p z x = x := by simp [sw, h1, h2]

theorem sw_left (p z : U) : sw p z p = z := by simp [sw]

theorem consL_mem : ∀ (l : List U) (g : Nat → U) (i : Nat), consL l g i ∈ l ∨ ∃ j, consL l g i = g j
  | [], g, i => .inr ⟨i, rfl⟩
  | d :: l, g, i => by
      rcases consL_mem l (cons d g) i with h | ⟨j, h⟩
      · exact .inl (.tail _ h)
      · cases j with
        | zero => left; show consL l (cons d g) i ∈ _; rw [h]; exact .head _
        | succ j => exact .inr ⟨j, h⟩

/-! ### The union of two worlds, and of a chain -/

/-- The union of two worlds, if some tuple is still missing. -/
def join (u v : Rw n) (m : List U) (h1 : m.length = n + 1) (h2 : ∀ x, x ∈ m → v.D x)
    (h3 : ¬ u.Q m) (h4 : ¬ v.Q m) : Rw n where
  D x := u.D x ∨ v.D x
  Q l := u.Q l ∨ v.Q l
  enum k := if k % 2 = 0 then u.enum (k / 2) else v.enum (k / 2)
  enum_iff x := by
    constructor
    · rintro (h | h)
      · obtain ⟨k, hk⟩ := (u.enum_iff x).1 h
        exact ⟨2 * k, by simp [hk]⟩
      · obtain ⟨k, hk⟩ := (v.enum_iff x).1 h
        refine ⟨2 * k + 1, ?_⟩
        have e : (2 * k + 1) / 2 = k := by omega
        have e' : ¬ (2 * k + 1) % 2 = 0 := by omega
        simp only [ite_eq_right e', e, hk]
    · rintro ⟨k, rfl⟩
      by_cases hk : k % 2 = 0
      · simp only [ite_eq_left hk]; exact .inl (u.enum_mem _)
      · simp only [ite_eq_right hk]; exact .inr (v.enum_mem _)
  dom l hl x hx := hl.imp (fun h => u.dom l h x hx) fun h => v.dom l h x hx
  miss := ⟨m, h1, fun x hx => .inr (h2 x hx), fun h => h.elim h3 h4⟩

/-- The union of a chain, if some tuple is still missing. -/
def lim (c : Nat → Rw n) (m : List U) (h1 : m.length = n + 1) (h2 : ∀ x, x ∈ m → (c 0).D x)
    (h3 : ∀ i, ¬ (c i).Q m) : Rw n where
  D x := ∃ i, (c i).D x
  Q l := ∃ i, (c i).Q l
  enum k := (c (unp k).1).enum (unp k).2
  enum_iff x := by
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨k, hk⟩ := ((c i).enum_iff x).1 hi
      obtain ⟨j, hj⟩ := unp_surj i k
      exact ⟨j, by simp only [hj, hk]⟩
    · rintro ⟨k, rfl⟩; exact ⟨_, (c _).enum_mem _⟩
  dom l := fun ⟨i, h⟩ x hx => ⟨i, (c i).dom l h x hx⟩
  miss := ⟨m, h1, fun x hx => ⟨0, h2 x hx⟩, fun ⟨i, h⟩ => h3 i h⟩

/-- The model has limits. Good worlds are those above `w` in which the tuple `m` is missing. -/
def limits (w : Rw n) (m : List U) (h1 : m.length = n + 1) : Limits (Rw n) where
  Le := Le
  refl := Le.refl
  trans := Le.trans
  D := D
  mono h hx := h.dom _ hx
  enum := enum
  enum_iff := enum_iff
  good v := Le w v ∧ (∀ x, x ∈ m → v.D x) ∧ ¬ v.Q m
  sup c h0 _ := ⟨lim c m h1 (h0 0).2.1 fun i => (h0 i).2.2,
    ⟨(h0 0).1.trans ⟨fun _ h => ⟨0, h⟩, fun _ h => ⟨0, h⟩⟩, fun x hx => ⟨0, (h0 0).2.1 x hx⟩,
      fun ⟨i, h⟩ => (h0 i).2.2 h⟩, fun i => ⟨fun _ h => ⟨i, h⟩, fun _ h => ⟨i, h⟩⟩, fun _ h => h⟩

/-! ### The axioms for at most `n` quantifiers -/

/-- Add the elements of a list to the domain. -/
def addL (w : Rw n) (e : Nat → U) : Rw n where
  D x := w.D x ∨ ∃ k, e k = x
  Q := w.Q
  enum k := if k % 2 = 0 then w.enum (k / 2) else e (k / 2)
  enum_iff x := by
    constructor
    · rintro (h | ⟨k, rfl⟩)
      · obtain ⟨k, hk⟩ := (w.enum_iff x).1 h
        exact ⟨2 * k, by simp [hk]⟩
      · refine ⟨2 * k + 1, ?_⟩
        have e1 : (2 * k + 1) / 2 = k := by omega
        have e2 : ¬ (2 * k + 1) % 2 = 0 := by omega
        simp only [ite_eq_right e2, e1]
    · rintro ⟨k, rfl⟩
      by_cases hk : k % 2 = 0
      · simp only [ite_eq_left hk]; exact .inl (w.enum_mem _)
      · simp only [ite_eq_right hk]; exact .inr ⟨_, rfl⟩
  dom l hl x hx := .inl (w.dom l hl x hx)
  miss := by
    obtain ⟨m, h1, h2, h3⟩ := w.miss
    exact ⟨m, h1, fun x hx => .inl (h2 x hx), h3⟩

/-- Remove an individual `p` and a tuple `t` without `p`. -/
noncomputable def remove (v : Rw n) (p : U) (t : List U) (d : U) (hd : v.D d) (hdp : d ≠ p)
    (h1 : t.length = n + 1) (h2 : ∀ x, x ∈ t → v.D x ∧ x ≠ p) : Rw n where
  D x := v.D x ∧ x ≠ p
  Q l := v.Q l ∧ l ≠ t ∧ p ∉ l
  enum k := by
    classical
    exact if v.enum k = p then d else v.enum k
  enum_iff x := by
    constructor
    · rintro ⟨h, hx⟩
      obtain ⟨k, rfl⟩ := (v.enum_iff x).1 h
      exact ⟨k, by simp [hx]⟩
    · rintro ⟨k, rfl⟩
      by_cases hk : v.enum k = p
      · simp only [ite_eq_left hk]; exact ⟨hd, hdp⟩
      · simp only [ite_eq_right hk]; exact ⟨v.enum_mem k, hk⟩
  dom l hl x hx := ⟨v.dom l hl.1 x hx, fun e => hl.2.2 (e ▸ hx)⟩
  miss := ⟨t, h1, h2, fun h => h.2.1 rfl⟩

/-- The axioms for at most `n` quantifiers are true everywhere. -/
theorem sat_lkurN {k : Nat} (hk : k ≤ n) (a : MFml) (w : Rw n) (g : Nat → U) (hg : w.Good g) :
    Sat (lkurN k a) w g := by
  intro h
  -- The tuple `m` consists of `n + 1` different new individuals.
  let m := (List.range (n + 1)).map (fr w.enum)
  have hm1 : m.length = n + 1 := by simp [m]
  have hm2 : ∀ x, x ∈ m → ¬ w.D x := fun x hx => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
    exact fr_not_mem w i
  have hm3 : m.Nodup := by
    refine List.pairwise_map.2 (List.nodup_range.imp fun hab e => hab (fr_inj _ e))
  have hm0 : m ≠ [] := fun e => by rw [e] at hm1; simp at hm1
  obtain ⟨t, ht1, ht2, ht3⟩ := w.miss
  let L := limits w m hm1
  have hstart : L.good (addL w (fr w.enum)) := by
    refine ⟨⟨fun _ h => .inl h, fun _ h => h⟩, fun x hx => ?_, fun hq => ?_⟩
    · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
      exact .inr ⟨i, rfl⟩
    · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil m hm0
      exact hm2 x hx (w.dom m hq x hx)
  obtain ⟨s, hs, _, h1⟩ := L.point (n := k) (K := fun l v => Sat (.box a) v (consL l g))
    (fun huv h u hu => h u (Le.trans huv hu))
    (fun v hv l hl hD => by
      obtain ⟨hwv, hmv, hmq⟩ := hv
      -- Some element `p` of `m` does not occur in `l`.
      obtain ⟨p, hp, hpl⟩ := exists_not_mem m l hm3 (by omega)
      have hpw : ¬ w.D p := hm2 p hp
      have hgp : ∀ i, g i ≠ p := fun i e => hpw (e ▸ hg i)
      -- We go to a smaller world without `p`.
      let v' := remove v p t (g 0) (hwv.dom _ (hg 0)) (hgp 0) ht1
        fun x hx => ⟨hwv.dom x (ht2 x hx), fun e => hpw (e ▸ ht2 x hx)⟩
      have hwv' : Le w v' := ⟨fun x hx => ⟨hwv.dom x hx, fun e => hpw (e ▸ hx)⟩,
        fun q hq => ⟨hwv.rel q hq, fun e => ht3 (e ▸ hq), fun hp => hpw (w.dom q hq p hp)⟩⟩
      have hl' : ∀ x, x ∈ l → v'.D x := fun x hx => ⟨hD x hx, fun e => hpl (e ▸ hx)⟩
      obtain ⟨u, hu, hua⟩ := sat_dia.1 ((sat_alls k _ v' g).1 (h v' hwv') l hl hl')
      -- We exchange `p` and a new individual, so that `p` does not occur.
      let z := fr u.enum 0
      have hz : ¬ u.D z := fr_not_mem u 0
      have fix : ∀ x, v'.D x → sw p z x = x := fun x hx =>
        sw_of_ne hx.2 fun e => hz (e ▸ hu.dom x hx)
      let u' := swap p z u
      have hpu : ¬ u'.D p := fun hp => hz (by have hp : u.D (sw p z p) := hp; rwa [sw_left] at hp)
      have hvu : Le v' u' := by
        refine ⟨fun x hx => ?_, fun q hq => ?_⟩
        · show u.D (sw p z x); rw [fix x hx]; exact hu.dom x hx
        · show u.Q (q.map (sw p z))
          have : q.map (sw p z) = q :=
            (List.map_congr_left fun x hx => fix x (v'.dom q hq x hx)).trans (List.map_id q)
          rw [this]; exact hu.rel q hq
      have hua' : Sat (.box a) u' (consL l g) := by
        have := (sat_swap p z (.box a) u (consL l g)).1 hua
        have e : (fun i => sw p z (consL l g i)) = consL l g := by
          funext i
          refine fix _ ?_
          rcases consL_mem l g i with h | ⟨j, h⟩
          · exact hl' _ h
          · rw [h]; exact hwv'.dom _ (hg j)
        rwa [e] at this
      -- Now we add what we have removed.
      let r := join u' v m hm1 hmv (fun hq => hpu (u'.dom m hq p hp)) hmq
      have hur : Le u' r := ⟨fun _ h => .inl h, fun _ h => .inl h⟩
      have hvr : Le v r := ⟨fun _ h => .inr h, fun _ h => .inr h⟩
      exact ⟨r, ⟨hwv.trans hvr, fun x hx => .inr (hmv x hx),
        fun hq => hq.elim (fun hq => hpu (u'.dom m hq p hp)) hmq⟩, hvr,
        fun y hy => hua' y (hur.trans hy)⟩)
    _ hstart
  exact sat_dia.2 ⟨s, hs.1, (sat_alls k a s g).2 fun l hl hD => h1 l hl hD s (Le.refl s)⟩

/-! ### The axiom for `n + 1` quantifiers fails -/

/-- The atom `P xₙ … x₀`. -/
def full (n : Nat) : MFml := .atom 0 (List.range (n + 1))

theorem consL_range : ∀ (l : List U) (g : Nat → U) (k : Nat),
    (List.range (l.length + k)).map (consL l g) = l.reverse ++ (List.range k).map g
  | [], g, k => by simp [consL]
  | d :: l, g, k => by
      have := consL_range l (cons d g) (k + 1)
      have e : (d :: l).length + k = l.length + (k + 1) := by simp only [List.length_cons]; omega
      rw [e]
      show (List.range (l.length + (k + 1))).map (consL l (cons d g)) = _
      rw [this, List.range_succ_eq_map, List.map_cons, List.map_map, List.reverse_cons,
        List.append_assoc]
      rfl

theorem sat_full {l : List U} (hl : l.length = n + 1) (w : Rw n) (g : Nat → U) :
    Sat (full n) w (consL l g) ↔ w.Q l.reverse := by
  have := consL_range l g 0
  simp only [Nat.add_zero, List.range_zero, List.map_nil, List.append_nil] at this
  show 0 = 0 ∧ w.Q ((List.range (n + 1)).map (consL l g)) ↔ _
  rw [← hl, this]
  exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

/-- Add a new individual and a tuple of old ones. -/
def addT (w : Rw n) (t : List U) (ht : ∀ x, x ∈ t → w.D x) : Rw n where
  D x := (addL w fun _ => fr w.enum 0).D x
  Q l := w.Q l ∨ l = t
  enum := (addL w fun _ => fr w.enum 0).enum
  enum_iff := (addL w fun _ => fr w.enum 0).enum_iff
  dom l hl x hx := hl.elim (fun h => .inl (w.dom l h x hx)) fun h => .inl (ht x (h ▸ hx))
  miss := by
    have hz := fr_not_mem w 0
    have hm : fr w.enum 0 ∈ List.replicate (n + 1) (fr w.enum 0) := by simp
    refine ⟨List.replicate (n + 1) (fr w.enum 0), by simp, fun x hx => ?_, fun h => ?_⟩
    · rw [List.eq_of_mem_replicate hx]; exact .inr ⟨0, rfl⟩
    · rcases h with h | h
      · exact hz (w.dom _ h _ hm)
      · exact hz (ht _ (h ▸ hm))

theorem not_sat_lkurN_succ (w : Rw n) (g : Nat → U) : ¬ Sat (lkurN (n + 1) (full n)) w g := by
  intro h
  have h1 : Sat (.box (alls (n + 1) (.neg (.box (.neg (.box (full n))))))) w g := by
    intro v _
    refine (sat_alls _ _ v g).2 fun l hl hD => sat_dia.2 ?_
    refine ⟨addT v l.reverse fun x hx => hD x (List.mem_reverse.1 hx),
      ⟨fun _ h => .inl h, fun _ h => .inl h⟩, fun u hu => (sat_full hl u g).2 (hu.rel _ (.inr rfl))⟩
  obtain ⟨v, _, hv⟩ := sat_dia.1 (h h1)
  obtain ⟨m, hm1, hm2, hm3⟩ := v.miss
  have := (sat_full (by simp [hm1]) v g).1
    ((sat_alls _ _ v g).1 hv m.reverse (by simp [hm1]) fun x hx => hm2 x (List.mem_reverse.1 hx))
  rw [List.reverse_reverse] at this
  exact hm3 this

/-- There is a world. -/
def start (n : Nat) : Rw n where
  D x := x = fun _ => 0
  Q _ := False
  enum _ := fun _ => 0
  enum_iff x := ⟨fun h => ⟨0, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
  dom _ h := h.elim
  miss := ⟨List.replicate (n + 1) fun _ => 0, by simp, fun _ hx => List.eq_of_mem_replicate hx, id⟩

end Rw

/-- **The chain is strictly ascending.** `QLKurN n` does not prove the axiom for a block of
`n + 1` quantifiers. -/
theorem not_qlkurN_succ (n : Nat) : ¬ QLKurN n (lkurN (n + 1) (Rw.full n)) := fun h =>
  Rw.not_sat_lkurN_succ (Rw.start n) (fun _ _ => 0) <|
    Rw.sat_of_prf (by rintro _ ⟨k, a, hk, rfl⟩ w g hg; exact Rw.sat_lkurN hk a w g hg) h _ _
      fun _ => rfl

end QGrzCompanion
