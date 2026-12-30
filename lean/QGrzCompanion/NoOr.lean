import QGrzCompanion.Canonical

/-!
# Formulas without disjunction

For formulas without `∨` the translation into `QGrz` is faithful: if `QGrz` proves `T a`, then
`QInt` proves `a` (`no_or`). So the disjunction in `Θ` cannot be avoided.

We build a new Kripke model from the canonical model of `QInt`. A *path* is an ascending sequence
of worlds of the canonical model, together with a sequence of individuals as labels. The worlds of
the new model are the nonempty sets of paths that depend on finitely many entries only, and the
order is reverse inclusion. The individuals are functions on paths that depend on finitely many
entries only.

* A formula without `∨` is forced at a set of paths if and only if it is forced on all paths of
  the set (`truth`).
* For every modal formula there are finitely many properties of worlds and individuals of the
  canonical model, such that the truth of the formula depends only on the question which of these
  properties occur (`determined`). When we go up, fewer properties occur. So the truth value of a
  formula changes only finitely often, and Grzegorczyk's axiom is true (`grz_true`).
-/

namespace QGrzCompanion

theorem World.S_all (w : World) {a : IFml} {g : Nat → U} (hg : w.Good g) (h : w.S (.all a) g) {d : U}
    (hd : w.D d) : w.S a (cons d g) :=
  (sat_T a w _ (hg.cons hd)).1 ((sat_T (.all a) w g hg).2 h w (Le.refl w) d hd)

theorem World.S_ex (w : World) {a : IFml} {g : Nat → U} (hg : w.Good g) {d : U} (hd : w.D d)
    (h : w.S a (cons d g)) : w.S (.ex a) g :=
  (sat_T (.ex a) w g hg).1 ⟨d, hd, (sat_T a w _ (hg.cons hd)).2 h⟩

namespace NoOr

open World

/-! ## Paths -/

/-- Sequences of worlds with labels. -/
abbrev Seq := Nat → World × U

/-- The worlds ascend. -/
def Asc (o : Seq) : Prop := ∀ n, Le (o n).1 (o (n + 1)).1

/-- The first entries, up to number `K`, are the same. -/
def Agree (K : Nat) (o o' : Seq) : Prop := ∀ n, n ≤ K → o n = o' n

theorem Asc.le {o : Seq} (h : Asc o) {i j : Nat} (hij : i ≤ j) : Le (o i).1 (o j).1 := by
  induction hij with
  | refl => exact Le.refl _
  | step _ ih => exact ih.trans (h _)

theorem Agree.mono {K K' : Nat} (h : K ≤ K') {o o' : Seq} (ha : Agree K' o o') : Agree K o o' :=
  fun n hn => ha n (Nat.le_trans hn h)

/-- After the entry with number `K` the path stays at the world `u`. -/
def jump (o : Seq) (K : Nat) (u : World) (x : U) : Seq := fun n => if n ≤ K then o n else (u, x)

theorem jump_agree (o : Seq) (K : Nat) (u : World) (x : U) : Agree K o (jump o K u x) := fun n hn => by
  simp [jump, hn]

theorem jump_late (o : Seq) {K n : Nat} (h : K < n) (u : World) (x : U) : jump o K u x n = (u, x) := by
  simp [jump, Nat.not_le.2 h]

theorem jump_asc {o : Seq} (ho : Asc o) {K : Nat} {u : World} (hu : Le (o K).1 u) (x : U) :
    Asc (jump o K u x) := fun n => by
  by_cases h : n + 1 ≤ K
  · simp only [jump, h, Nat.le_of_succ_le h, ite_true]; exact ho n
  · by_cases h' : n ≤ K
    · have : n = K := by omega
      subst this
      simp only [jump, Nat.le_refl, h, ite_true, ite_false]; exact hu
    · simp only [jump, h, h', ite_false]; exact Le.refl _

/-! ## The new model -/

/-- A world: a nonempty set of paths that depends on finitely many entries. -/
structure Wo where
  S : Seq → Prop
  asc : ∀ o, S o → Asc o
  fin : ∃ K, ∀ o o', Asc o' → Agree K o o' → S o → S o'
  ne : ∃ o, S o

/-- The order is reverse inclusion. -/
def Sub (w v : Wo) : Prop := ∀ o, v.S o → w.S o

/-- Functions on paths. -/
abbrev El := Seq → U

/-- The values of an assignment on a path. -/
def ev (g : Nat → El) (o : Seq) : Nat → U := fun i => g i o

theorem ev_cons (a : El) (g : Nat → El) (o : Seq) : ev (cons a g) o = cons (a o) (ev g o) := by
  funext i; cases i <;> rfl

/-- The function depends on the entries up to `K`, and its values are individuals of the world
with number `K` of the path. -/
def InD (w : Wo) (a : El) (K : Nat) : Prop :=
  (∀ o o', Agree K o o' → a o = a o') ∧ ∀ o, w.S o → (o K).1.D (a o)

/-- Everything depends on the entries up to `K`. -/
structure Ok (w : Wo) (g : Nat → El) (K : Nat) : Prop where
  fin : ∀ o o', Asc o' → Agree K o o' → w.S o → w.S o'
  val : ∀ i, InD w (g i) K

/-- The individuals of a world. -/
def Dm (w : Wo) (a : El) : Prop := ∃ K, InD w a K

theorem InD.mono {w : Wo} {a : El} {K K' : Nat} (h : K ≤ K') (ha : InD w a K) : InD w a K' :=
  ⟨fun o o' hoo => ha.1 o o' (hoo.mono h), fun o ho => ((w.asc o ho).le h).dom _ (ha.2 o ho)⟩

theorem Ok.mono {w : Wo} {g : Nat → El} {K K' : Nat} (h : K ≤ K') (hg : Ok w g K) : Ok w g K' :=
  ⟨fun o o' ho hoo => hg.fin o o' ho (hoo.mono h), fun i => (hg.val i).mono h⟩

theorem InD.sub {w v : Wo} {a : El} {K : Nat} (h : Sub w v) (ha : InD w a K) : InD v a K :=
  ⟨ha.1, fun o ho => ha.2 o (h o ho)⟩

theorem Ok.sub {w v : Wo} {g : Nat → El} {K : Nat} (h : Sub w v) (hg : Ok w g K) : ∃ K', K ≤ K' ∧ Ok v g K' := by
  obtain ⟨k, hk⟩ := v.fin
  exact ⟨K + k, Nat.le_add_right _ _, fun o o' ho hoo => hk o o' ho (hoo.mono (Nat.le_add_left _ _)),
    fun i => ((hg.val i).sub h).mono (Nat.le_add_right _ _)⟩

theorem Ok.cons {w : Wo} {g : Nat → El} {K K' : Nat} (hg : Ok w g K) {a : El} (ha : InD w a K') :
    Ok w (cons a g) (K + K') :=
  ⟨(hg.mono (Nat.le_add_right _ _)).fin, fun i => by
    cases i with
    | zero => exact ha.mono (Nat.le_add_left _ _)
    | succ i => exact (hg.val i).mono (Nat.le_add_right _ _)⟩

theorem Ok.good {w : Wo} {g : Nat → El} {K : Nat} (hg : Ok w g K) {o : Seq} (ho : w.S o) :
    (o K).1.Good (ev g o) := fun i => (hg.val i).2 o ho

theorem Ok.ev {w : Wo} {g : Nat → El} {K : Nat} (hg : Ok w g K) {o o' : Seq} (h : Agree K o o') :
    ev g o = ev g o' := funext fun i => (hg.val i).1 o o' h

/-- A path of `w` can go to every world above. -/
theorem Ok.jump {w : Wo} {g : Nat → El} {K : Nat} (hg : Ok w g K) {o : Seq} (ho : w.S o) {u : World}
    (hu : Le (o K).1 u) (x : U) : w.S (jump o K u x) ∧ NoOr.ev g (NoOr.jump o K u x) = NoOr.ev g o :=
  ⟨hg.fin o _ (jump_asc (w.asc o ho) hu x) (jump_agree o K u x) ho, (hg.ev (jump_agree o K u x)).symm⟩

/-- Truth of a modal formula at a world. An atom is true if it is true on all paths, from some
entry on. -/
def Sat : MFml → Wo → (Nat → El) → Prop
  | .atom p xs, w, g => ∃ K, ∀ n, K ≤ n → ∀ o, w.S o → (o n).1.S (.atom p xs) (ev g o)
  | .bot, _, _ => False
  | .and a b, w, g => Sat a w g ∧ Sat b w g
  | .or a b, w, g => Sat a w g ∨ Sat b w g
  | .imp a b, w, g => Sat a w g → Sat b w g
  | .all a, w, g => ∀ d, Dm w d → Sat a w (cons d g)
  | .ex a, w, g => ∃ d, Dm w d ∧ Sat a w (cons d g)
  | .box a, w, g => ∀ v, Sub w v → Sat a v g

theorem sat_ren : ∀ (a : MFml) (f : Nat → Nat) (w : Wo) (g : Nat → El),
    Sat (a.ren f) w g ↔ Sat a w fun n => g (f n)
  | .atom p xs, f, w, g => exists_congr fun K => forall_congr' fun n => imp_congr Iff.rfl <|
      forall_congr' fun o => imp_congr Iff.rfl ((o n).1.ren (.atom p xs) f (ev g o))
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
theorem sat_of_prf {Ax : MFml → Prop} (hAx : ∀ a, Ax a → ∀ w g K, Ok w g K → Sat a w g) {a : MFml}
    (h : MPrf Ax a) : ∀ w g K, Ok w g K → Sat a w g := by
  induction h with
  | extra h => exact hAx _ h
  | k a b => exact fun _ _ _ _ ha _ => ha
  | s a b c => exact fun _ _ _ _ h1 h2 ha => h1 ha (h2 ha)
  | andI a b => exact fun _ _ _ _ ha hb => ⟨ha, hb⟩
  | andL a b => exact fun _ _ _ _ h => h.1
  | andR a b => exact fun _ _ _ _ h => h.2
  | orL a b => exact fun _ _ _ _ h => .inl h
  | orR a b => exact fun _ _ _ _ h => .inr h
  | orE a b c => exact fun _ _ _ _ h1 h2 h => h.elim h1 h2
  | dne a => exact fun _ _ _ _ h => Classical.not_not.1 h
  | allE a t => intro w g K hg h; rw [sat_ren, cons_inst]; exact h _ ⟨K, hg.val t⟩
  | allD a b => exact fun w g _ _ h hb d hd => h d hd ((sat_ren b Nat.succ w _).2 hb)
  | exI a t => intro w g K hg h; rw [sat_ren, cons_inst] at h; exact ⟨_, ⟨K, hg.val t⟩, h⟩
  | exD a b => exact fun w g _ _ h ⟨d, hd, ha⟩ => (sat_ren b Nat.succ w _).1 (h d hd ha)
  | boxK a b => exact fun _ _ _ _ h1 h2 v hv => h1 v hv (h2 v hv)
  | boxT a => exact fun w _ _ _ h => h w fun _ h => h
  | box4 a => exact fun _ _ _ _ h v hv u hu => h u fun o ho => hv o (hu o ho)
  | mp _ _ ih1 ih2 => exact fun w g K hg => ih1 w g K hg (ih2 w g K hg)
  | gen _ ih => exact fun w g K hg d ⟨K', hd⟩ => ih w _ _ (hg.cons hd)
  | nec _ ih =>
    intro w g K hg v hv
    obtain ⟨K', _, h⟩ := hg.sub hv
    exact ih v g K' h

/-! ## Formulas without disjunction -/

/-- The formula does not contain `∨`. -/
def OrFree : IFml → Prop
  | .atom _ _ => True
  | .bot => True
  | .and a b => OrFree a ∧ OrFree b
  | .or _ _ => False
  | .imp a b => OrFree a ∧ OrFree b
  | .all a => OrFree a
  | .ex a => OrFree a

/-- The set of paths that agree with `o` and then go to `u`. -/
def cone (w : Wo) {g : Nat → El} {K : Nat} (hg : Ok w g K) (o : Seq) (ho : w.S o) (u : World)
    (hu : Le (o K).1 u) : Wo where
  S o' := w.S o' ∧ Agree K o o' ∧ (o' (K + 1)).1 = u
  asc o' h := w.asc o' h.1
  fin := ⟨K + 1, fun o1 o2 h2 h12 ⟨h, h', h''⟩ =>
    ⟨hg.fin o1 o2 h2 (h12.mono (Nat.le_succ K)) h, fun n hn => (h' n hn).trans (h12 n (by omega)),
      by rw [← h12 (K + 1) (Nat.le_refl _)]; exact h''⟩⟩
  ne := ⟨jump o K u fun _ => 0, (hg.jump ho hu _).1, jump_agree _ _ _ _, by
    rw [jump_late o (Nat.lt_succ_self K)]⟩

/-- A formula without `∨` is forced at `w` if and only if it is forced on all paths of `w`. -/
theorem truth : ∀ (a : IFml), OrFree a → ∀ (w : Wo) (g : Nat → El) (K : Nat), Ok w g K →
    (Sat (T a) w g ↔ ∀ o, w.S o → (o K).1.S a (ev g o))
  | .atom p xs, _, w, g, K, hg => by
      constructor
      · intro h o ho
        obtain ⟨K', h⟩ := h w fun _ h => h
        -- Go to a path that does not move after `K`.
        obtain ⟨h1, h2⟩ := hg.jump ho (Le.refl _) (fun _ => 0)
        have h := h (K' + K + 1) (by omega) _ h1
        rwa [h2, jump_late o (by omega)] at h
      · intro h v hv
        exact ⟨K, fun n hn o ho => ((v.asc o ho).le hn).thy _ _ (hg.good (hv o ho)) (h o (hv o ho))⟩
  | .bot, _, w, g, K, hg => by
      refine ⟨fun h => h.elim, fun h => ?_⟩
      obtain ⟨o, ho⟩ := w.ne
      exact (o K).1.bot (hg.good ho) (h o ho)
  | .and a b, hf, w, g, K, hg => by
      refine (and_congr (truth a hf.1 w g K hg) (truth b hf.2 w g K hg)).trans ⟨fun h o ho => ?_, fun h => ⟨fun o ho => ?_, fun o ho => ?_⟩⟩
      · exact (o K).1.mp (hg.good ho) ((o K).1.S_mp1 (hg.good ho) (.andI a b) (h.1 o ho)) (h.2 o ho)
      · exact (o K).1.S_mp1 (hg.good ho) (.andL a b) (h o ho)
      · exact (o K).1.S_mp1 (hg.good ho) (.andR a b) (h o ho)
  | .imp a b, hf, w, g, K, hg => by
      constructor
      · intro h o ho
        refine Classical.not_not.1 fun hn => ?_
        obtain ⟨u, hu, ha, hb⟩ := (o K).1.not_imp (hg.good ho) hn
        let v := cone w hg o ho u hu
        have hwv : Sub w v := fun _ h => h.1
        have hv : Ok v g (K + 1) := ⟨fun o1 o2 h2 h12 ⟨h, h', h''⟩ =>
          ⟨hg.fin o1 o2 h2 (h12.mono (Nat.le_succ K)) h, fun n hn => (h' n hn).trans (h12 n (by omega)),
            by rw [← h12 (K + 1) (Nat.le_refl _)]; exact h''⟩, fun i => ((hg.val i).sub hwv).mono (Nat.le_succ K)⟩
        have h1 := h v hwv ((truth a hf.1 v g _ hv).2 fun o' ho' => by
          rw [ho'.2.2, ← hg.ev ho'.2.1]; exact ha)
        obtain ⟨o', ho'⟩ := v.ne
        have h2 := (truth b hf.2 v g _ hv).1 h1 o' ho'
        rw [ho'.2.2, ← hg.ev ho'.2.1] at h2
        exact hb h2
      · intro h v hv ha
        obtain ⟨K', hK, hv'⟩ := hg.sub hv
        refine (truth b hf.2 v g K' hv').2 fun o ho => ?_
        refine (o K').1.mp (hv'.good ho) ?_ ((truth a hf.1 v g K' hv').1 ha o ho)
        exact ((v.asc o ho).le hK).thy _ _ (hg.good (hv o ho)) (h o (hv o ho))
  | .all a, hf, w, g, K, hg => by
      constructor
      · intro h o ho
        refine Classical.not_not.1 fun hn => ?_
        obtain ⟨u, hu, d, hd, hb⟩ := (o K).1.not_all (hg.good ho) hn
        let v := cone w hg o ho u hu
        have hwv : Sub w v := fun _ h => h.1
        have hv : Ok v g (K + 1) := ⟨fun o1 o2 h2 h12 ⟨h, h', h''⟩ =>
          ⟨hg.fin o1 o2 h2 (h12.mono (Nat.le_succ K)) h, fun n hn => (h' n hn).trans (h12 n (by omega)),
            by rw [← h12 (K + 1) (Nat.le_refl _)]; exact h''⟩, fun i => ((hg.val i).sub hwv).mono (Nat.le_succ K)⟩
        have hdv : InD v (fun _ => d) (K + 1) := ⟨fun _ _ _ => rfl, fun o' ho' => by rw [ho'.2.2]; exact hd⟩
        have hv' : Ok v (cons (fun _ => d) g) (K + 1) := ⟨hv.fin, fun i => by
          cases i with
          | zero => exact hdv
          | succ i => exact hv.val i⟩
        have h1 := h v hwv _ ⟨_, hdv⟩
        obtain ⟨o', ho'⟩ := v.ne
        have h2 := (truth a hf v _ _ hv').1 h1 o' ho'
        rw [ho'.2.2, ev_cons, ← hg.ev ho'.2.1] at h2
        exact hb h2
      · intro h v hv d ⟨K1, hd⟩
        obtain ⟨K', hK, hv'⟩ := hg.sub hv
        have hv2 := hv'.cons hd
        refine (truth a hf v _ _ hv2).2 fun o ho => ?_
        rw [ev_cons]
        have h1 := ((v.asc o ho).le (Nat.le_trans hK (Nat.le_add_right K' K1))).thy _ _ (hg.good (hv o ho)) (h o (hv o ho))
        have hgood := hv2.good ho
        rw [ev_cons] at hgood
        exact (o (K' + K1)).1.S_all (fun i => hgood (i + 1)) h1 (hgood 0)
  | .ex a, hf, w, g, K, hg => by
      constructor
      · rintro ⟨d, ⟨K1, hd⟩, h⟩ o ho
        have hw := hg.cons hd
        -- Go to a path that does not move after `K`.
        obtain ⟨h1, h2⟩ := hg.jump ho (Le.refl _) (fun _ => 0)
        have h := (truth a hf w _ _ hw).1 h _ h1
        have hgood := hw.good h1
        have e : (jump o K (o K).1 (fun _ => 0) (K + K1)).1 = (o K).1 := by
          by_cases hK : K1 = 0
          · subst hK; simp [jump]
          · rw [jump_late o (by omega)]
        rw [ev_cons, h2, e] at h hgood
        exact (o K).1.S_ex (fun i => hgood (i + 1)) (hgood 0) h
      · intro h
        -- The witness is a function of the world and of the values of the assignment.
        classical
        let f : World → (Nat → U) → U := fun u e => if h : ∃ d, u.D d ∧ u.S a (cons d e) then h.choose else u.enum 0
        let d : El := fun o => f (o K).1 (ev g o)
        have hd : ∀ o, w.S o → (o K).1.D (d o) ∧ (o K).1.S a (cons (d o) (ev g o)) := fun o ho => by
          have hex := (o K).1.ex (hg.good ho) (h o ho)
          simp only [d, f, dite_eq_left hex]
          exact hex.choose_spec
        have hdK : InD w d K := ⟨fun o o' hoo => by
          show f _ _ = f _ _
          rw [hoo K (Nat.le_refl K), hg.ev hoo], fun o ho => (hd o ho).1⟩
        have hw : Ok w (cons d g) K := ⟨hg.fin, fun i => by
          cases i with
          | zero => exact hdK
          | succ i => exact hg.val i⟩
        refine ⟨d, ⟨K, hdK⟩, (truth a hf w _ _ hw).2 fun o ho => ?_⟩
        rw [ev_cons]; exact (hd o ho).2

/-! ## Which properties occur -/

/-- The type has finitely many elements. -/
def Finite (I : Type) : Prop := ∃ l : List I, ∀ i, i ∈ l

theorem Finite.sum {I J : Type} : Finite I → Finite J → Finite (I ⊕ J)
  | ⟨l, hl⟩, ⟨m, hm⟩ => ⟨l.map .inl ++ m.map .inr, fun i => by
      cases i with
      | inl i => exact List.mem_append_left _ (List.mem_map_of_mem (hl i))
      | inr i => exact List.mem_append_right _ (List.mem_map_of_mem (hm i))⟩

/-- A finite type has finitely many subsets. -/
theorem Finite.pow {I : Type} : Finite I → Finite (I → Prop) := by
  classical
  rintro ⟨l, hl⟩
  have : ∀ l : List I, ∃ m : List (I → Prop), ∀ p : I → Prop, (∀ i, p i → i ∈ l) → p ∈ m := by
    intro l
    induction l with
    | nil => exact ⟨[fun _ => False], fun p hp => by
        have : p = fun _ => False := by
          funext i
          exact propext ⟨fun h => absurd (hp i h) (by simp), False.elim⟩
        rw [this]; exact .head _⟩
    | cons a l ih =>
      obtain ⟨m, hm⟩ := ih
      refine ⟨m ++ m.map fun p i => p i ∨ i = a, fun p hp => ?_⟩
      by_cases ha : p a
      · refine List.mem_append_right _ (List.mem_map.2 ⟨fun i => p i ∧ i ∈ l, hm _ fun i h => h.2, ?_⟩)
        funext i
        refine propext ⟨fun h => h.elim (fun h => h.1) fun h => h ▸ ha, fun h => ?_⟩
        by_cases hi : i = a
        · exact .inr hi
        · exact .inl ⟨h, (List.mem_cons.1 (hp i h)).resolve_left hi⟩
      · refine List.mem_append_left _ (hm p fun i h => (List.mem_cons.1 (hp i h)).resolve_left fun e => ha (e ▸ h))
  obtain ⟨m, hm⟩ := this l
  exact ⟨m, fun p => hm p fun i _ => hl i⟩

/-- A family of properties of a world of the canonical model with an assignment. -/
abbrev Fam (I : Type) := I → World → (Nat → U) → Prop

/-- The members of the family that hold at some world above `u`. -/
def Cs {I : Type} (P : Fam I) (u : World) (e : Nat → U) : I → Prop := fun i => ∃ v, Le u v ∧ P i v e

/-- The members of the family that occur at `w`. -/
def Oc {I : Type} (P : Fam I) (w : Wo) (g : Nat → El) (i : I) : Prop :=
  ∃ K, Ok w g K ∧ ∃ o, w.S o ∧ Cs P (o K).1 (ev g o) i

/-- The number `K` does not matter. -/
theorem oc_iff {I : Type} (P : Fam I) {w : Wo} {g : Nat → El} {K : Nat} (hg : Ok w g K) (i : I) :
    Oc P w g i ↔ ∃ o, w.S o ∧ Cs P (o K).1 (ev g o) i := by
  refine ⟨?_, fun h => ⟨K, hg, h⟩⟩
  rintro ⟨K', hg', o, ho, u, hu, hP⟩
  by_cases h : K ≤ K'
  · exact ⟨o, ho, u, ((w.asc o ho).le h).trans hu, hP⟩
  · obtain ⟨h1, h2⟩ := hg'.jump ho hu fun _ => 0
    refine ⟨_, h1, u, ?_, h2 ▸ hP⟩
    rw [jump_late o (by omega)]; exact Le.refl _

/-- When we go up, fewer members occur. -/
theorem oc_sub {I : Type} (P : Fam I) {w v : Wo} {g : Nat → El} {K : Nat} (hg : Ok w g K) (h : Sub w v)
    {i : I} (hi : Oc P v g i) : Oc P w g i := by
  obtain ⟨K', hK, hg'⟩ := hg.sub h
  obtain ⟨o, ho, u, hu, hP⟩ := (oc_iff P hg' i).1 hi
  exact (oc_iff P hg i).2 ⟨o, h o ho, u, ((v.asc o ho).le hK).trans hu, hP⟩

/-- The truth of `a` depends only on the question which members of the family occur. -/
def Det (a : MFml) {I : Type} (P : Fam I) : Prop :=
  ∀ w g K w' g' K', Ok w g K → Ok w' g' K' → (∀ i, Oc P w g i ↔ Oc P w' g' i) → Sat a w g → Sat a w' g'

theorem Det.box {a : MFml} {I : Type} {P : Fam I} (h : Det a P) :
    Det (.box a) (fun (R : I → Prop) u e => Cs P u e = R) := by
  intro w g K w' g' K' hg hg' hoc ha v' hv'
  obtain ⟨L, hL, hgv⟩ := hg'.sub hv'
  -- We build a world `v` above `w` where the same members occur as at `v'`.
  let Good : Seq → Prop := fun o => w.S o ∧ ∃ o', v'.S o' ∧ Cs P (o (K + 1)).1 (ev g o) = Cs P (o' L).1 (ev g' o')
  -- Every set that occurs at `v'` occurs at `w`.
  have key : ∀ o', v'.S o' → ∃ o, Good o ∧ Cs P (o (K + 1)).1 (ev g o) = Cs P (o' L).1 (ev g' o') := by
    intro o' ho'
    obtain ⟨o, ho, u, hu, hP⟩ := (oc_iff _ hg _).1 ((hoc (Cs P (o' L).1 (ev g' o'))).2
      ((oc_iff _ hg' _).2 ⟨o', hv' o' ho', _, (v'.asc o' ho').le hL, rfl⟩))
    obtain ⟨h1, h2⟩ := hg.jump ho hu fun _ => 0
    have e : Cs P (jump o K u (fun _ => 0) (K + 1)).1 (ev g (jump o K u fun _ => 0)) = Cs P (o' L).1 (ev g' o') := by
      rw [jump_late o (Nat.lt_succ_self K), h2]; exact hP
    exact ⟨_, ⟨h1, o', ho', e⟩, e⟩
  let v : Wo := {
    S := Good
    asc := fun o ho => w.asc o ho.1
    fin := ⟨K + 1, fun o1 o2 h2 h12 ⟨h, o', ho', e⟩ =>
      ⟨hg.fin o1 o2 h2 (h12.mono (Nat.le_succ K)) h, o', ho', by
        rw [← h12 (K + 1) (Nat.le_refl _), ← hg.ev (h12.mono (Nat.le_succ K))]; exact e⟩⟩
    ne := by
      obtain ⟨o', ho'⟩ := v'.ne
      obtain ⟨o, ho, _⟩ := key o' ho'
      exact ⟨o, ho⟩ }
  have hwv : Sub w v := fun _ h => h.1
  have hgv' : Ok v g (K + 1) := ⟨fun o1 o2 h2 h12 ⟨h, o', ho', e⟩ =>
      ⟨hg.fin o1 o2 h2 (h12.mono (Nat.le_succ K)) h, o', ho', by
        rw [← h12 (K + 1) (Nat.le_refl _), ← hg.ev (h12.mono (Nat.le_succ K))]; exact e⟩,
    fun i => ((hg.val i).sub hwv).mono (Nat.le_succ K)⟩
  refine h v g (K + 1) v' g' L hgv' hgv (fun i => ?_) (ha v hwv)
  rw [oc_iff P hgv' i, oc_iff P hgv i]
  constructor
  · rintro ⟨o, ⟨_, o', ho', e⟩, hc⟩
    exact ⟨o', ho', e ▸ hc⟩
  · rintro ⟨o', ho', hc⟩
    obtain ⟨o, ho, e⟩ := key o' ho'
    exact ⟨o, ho, e ▸ hc⟩

theorem Det.ex {a : MFml} {I : Type} {P : Fam I} (h : Det a P) :
    Det (.ex a) (fun (Q : (I → Prop) → Prop) u e => (fun R => ∃ x, u.D x ∧ Cs P u (cons x e) = R) = Q) := by
  classical
  rintro w g K w' g' K' hg hg' hoc ⟨d, ⟨K0, hd0⟩, ha⟩
  obtain ⟨K1, hK1, hd⟩ : ∃ K1, 0 < K1 ∧ InD w d K1 := ⟨K0 + 1, Nat.succ_pos _, hd0.mono (Nat.le_succ _)⟩
  have hw := hg.cons hd
  -- The sets that belong to the values of `d`.
  let Real : (I → Prop) → Prop := fun R => ∃ o, w.S o ∧ Cs P (o (K + K1)).1 (cons (d o) (ev g o)) = R
  -- For every path of `w'` there is a value whose set is one of these.
  have total : ∀ o', w'.S o' → ∃ x, (o' (K' + 1)).1.D x ∧ Real (Cs P (o' (K' + 1)).1 (cons x (ev g' o'))) := by
    intro o' ho'
    obtain ⟨o, ho, u, hu, hP⟩ := (oc_iff _ hg _).1 ((hoc _).2 ((oc_iff _ hg' _).2
      ⟨o', ho', (o' (K' + 1)).1, w'.asc o' ho' K', rfl⟩))
    obtain ⟨h1, h2⟩ := hg.jump ho hu fun _ => 0
    -- The value of `d` on the path that goes to `u`.
    obtain ⟨n, hn1, hn2⟩ : ∃ n, K + K1 ≤ n ∧ K < n := ⟨K + K1 + 1, by omega, by omega⟩
    have h3 := (hd.mono (K' := n) (by omega)).2 _ h1
    rw [jump_late o hn2] at h3
    have hR : (fun R => ∃ x, u.D x ∧ Cs P u (cons x (ev g o)) = R) (Cs P u (cons (d (jump o K u fun _ => 0)) (ev g o))) :=
      ⟨_, h3, rfl⟩
    rw [hP] at hR
    obtain ⟨x, hx, e⟩ := hR
    refine ⟨x, hx, _, h1, ?_⟩
    rw [e, h2, jump_late o (by omega)]
  -- Every set occurs.
  let f : World → U → (Nat → U) → U := fun u y e =>
    if u.D y ∧ Real (Cs P u (cons y e)) then y
    else if h : ∃ x, u.D x ∧ Real (Cs P u (cons x e)) then h.choose else u.enum 0
  let d' : El := fun o' => f (o' (K' + 1)).1 (o' (K' + 1)).2 (ev g' o')
  have hd' : ∀ o', w'.S o' → (o' (K' + 1)).1.D (d' o') ∧ Real (Cs P (o' (K' + 1)).1 (cons (d' o') (ev g' o'))) := by
    intro o' ho'
    by_cases hl : (o' (K' + 1)).1.D (o' (K' + 1)).2 ∧ Real (Cs P (o' (K' + 1)).1 (cons (o' (K' + 1)).2 (ev g' o')))
    · simp only [d', f, ite_eq_left hl]; exact hl
    · have ht := total o' ho'
      simp only [d', f, ite_eq_right hl, dite_eq_left ht]; exact ht.choose_spec
  have hdK : InD w' d' (K' + 1) := ⟨fun o o' hoo => by
    show f _ _ _ = f _ _ _
    rw [hoo (K' + 1) (Nat.le_refl _), hg'.ev (hoo.mono (Nat.le_succ K'))], fun o ho => (hd' o ho).1⟩
  have hw' := hg'.cons hdK
  have hw2 : Ok w' (cons d' g') (K' + 1) := ⟨(hg'.mono (Nat.le_succ K')).fin, fun i => by
    cases i with
    | zero => exact hdK
    | succ i => exact (hg'.val i).mono (Nat.le_succ K')⟩
  refine ⟨d', ⟨_, hdK⟩, h w _ _ w' _ _ hw hw2 (fun i => ?_) ha⟩
  rw [oc_iff P hw i, oc_iff P hw2 i]
  constructor
  · rintro ⟨o, ho, hc⟩
    rw [ev_cons] at hc
    -- Find a path of `w'` with the same set.
    obtain ⟨o', ho', u, hu, hP⟩ := (oc_iff _ hg' _).1 ((hoc _).1 ((oc_iff _ hg _).2
      ⟨o, ho, (o (K + K1)).1, (w.asc o ho).le (Nat.le_add_right K K1), rfl⟩))
    have hR : (fun R => ∃ x, (o (K + K1)).1.D x ∧ Cs P (o (K + K1)).1 (cons x (ev g o)) = R)
        (Cs P (o (K + K1)).1 (cons (d o) (ev g o))) := ⟨_, (hd.mono (Nat.le_add_left K1 K)).2 o ho, rfl⟩
    rw [← hP] at hR
    obtain ⟨x, hx, e⟩ := hR
    obtain ⟨h1, h2⟩ := hg'.jump ho' hu x
    refine ⟨_, h1, ?_⟩
    have hj : jump o' K' u x (K' + 1) = (u, x) := jump_late o' (Nat.lt_succ_self K') u x
    have hlab : u.D x ∧ Real (Cs P u (cons x (ev g' o'))) := ⟨hx, o, ho, e.symm⟩
    have hdj : d' (jump o' K' u x) = x := by
      simp only [d', f, hj, h2, ite_eq_left hlab]
    rw [ev_cons, hj, h2, hdj, e]; exact hc
  · rintro ⟨o', ho', hc⟩
    rw [ev_cons] at hc
    obtain ⟨o, ho, e⟩ := (hd' o' ho').2
    exact ⟨o, ho, by rw [ev_cons, e]; exact hc⟩

/-- For every modal formula there is a finite family of this kind. -/
theorem determined : ∀ a : MFml, ∃ I : Type, ∃ P : Fam I, Finite I ∧ Det a P
  | .atom p xs => by
      refine ⟨Unit, fun _ u e => ¬ u.S (.atom p xs) e, ⟨[()], fun _ => .head _⟩, ?_⟩
      rintro w g K w' g' K' hg hg' hoc ⟨K1, h⟩
      refine ⟨K', fun n hn o' ho' => Classical.not_not.1 fun hc => ?_⟩
      obtain ⟨o, ho, u, hu, hP⟩ := (oc_iff _ hg ()).1 ((hoc ()).2 ((oc_iff _ hg' ()).2
        ⟨o', ho', _, (w'.asc o' ho').le hn, hc⟩))
      obtain ⟨h1, h2⟩ := hg.jump ho hu fun _ => 0
      have h := h (K1 + K + 1) (by omega) _ h1
      rw [h2, jump_late o (by omega)] at h
      exact hP h
  | .bot => ⟨Unit, fun _ _ _ => False, ⟨[()], fun _ => .head _⟩, fun _ _ _ _ _ _ _ _ _ h => h⟩
  | .and a b => by
      obtain ⟨I, P, hI, hP⟩ := determined a
      obtain ⟨J, Q, hJ, hQ⟩ := determined b
      exact ⟨I ⊕ J, fun i => i.elim P Q, hI.sum hJ, fun w g K w' g' K' hg hg' hoc h =>
        ⟨hP w g K w' g' K' hg hg' (fun i => hoc (.inl i)) h.1, hQ w g K w' g' K' hg hg' (fun i => hoc (.inr i)) h.2⟩⟩
  | .or a b => by
      obtain ⟨I, P, hI, hP⟩ := determined a
      obtain ⟨J, Q, hJ, hQ⟩ := determined b
      exact ⟨I ⊕ J, fun i => i.elim P Q, hI.sum hJ, fun w g K w' g' K' hg hg' hoc h =>
        h.imp (hP w g K w' g' K' hg hg' fun i => hoc (.inl i)) (hQ w g K w' g' K' hg hg' fun i => hoc (.inr i))⟩
  | .imp a b => by
      obtain ⟨I, P, hI, hP⟩ := determined a
      obtain ⟨J, Q, hJ, hQ⟩ := determined b
      exact ⟨I ⊕ J, fun i => i.elim P Q, hI.sum hJ, fun w g K w' g' K' hg hg' hoc h ha =>
        hQ w g K w' g' K' hg hg' (fun i => hoc (.inr i))
          (h (hP w' g' K' w g K hg' hg (fun i => (hoc (.inl i)).symm) ha))⟩
  | .all a => by
      obtain ⟨I, P, hI, hP⟩ := determined a
      have hn : Det (.neg a) P := fun w g K w' g' K' hg hg' hoc h ha =>
        h (hP w' g' K' w g K hg' hg (fun i => (hoc i).symm) ha)
      have conv : ∀ {J : Type} {Q : Fam J}, Det (.ex (.neg a)) Q → Det (.all a) Q :=
        fun hQ w g K w' g' K' hg hg' hoc h d hd => Classical.not_not.1 fun hc => by
          obtain ⟨d, hd, h'⟩ := hQ w' g' K' w g K hg' hg (fun i => (hoc i).symm) ⟨d, hd, hc⟩
          exact h' (h d hd)
      exact ⟨_, _, hI.pow.pow, conv hn.ex⟩
  | .ex a => by
      obtain ⟨I, P, hI, hP⟩ := determined a
      exact ⟨_, _, hI.pow.pow, hP.ex⟩
  | .box a => by
      obtain ⟨I, P, hI, hP⟩ := determined a
      exact ⟨_, _, hI.pow, hP.box⟩

/-! ## Grzegorczyk's axiom -/

/-- Induction on the set of members that occur. -/
theorem shrink {I : Type} (hI : Finite I) {X : Type} (F : X → I → Prop) (C : X → Prop) (x : X) (hx : C x) :
    ∃ y, C y ∧ (∀ i, F y i → F x i) ∧ ∀ z, C z → (∀ i, F z i → F y i) → ∀ i, F y i → F z i := by
  classical
  obtain ⟨l, hl⟩ := hI
  let c : X → Nat := fun x => (l.filter fun i => decide (F x i)).length
  have mono : ∀ (l : List I) (p q : I → Prop), (∀ i, p i → q i) →
      (l.filter fun i => decide (p i)).length ≤ (l.filter fun i => decide (q i)).length := by
    intro l p q hpq
    induction l with
    | nil => exact Nat.le_refl _
    | cons a l ih =>
      by_cases hp : p a
      · simpa [List.filter_cons, hp, hpq a hp] using ih
      · by_cases hq : q a
        · simpa [List.filter_cons, hp, hq] using Nat.le_succ_of_le ih
        · simpa [List.filter_cons, hp, hq] using ih
  have strict : ∀ (l : List I) (p q : I → Prop), (∀ i, p i → q i) → ∀ i, i ∈ l → q i → ¬ p i →
      (l.filter fun i => decide (p i)).length < (l.filter fun i => decide (q i)).length := by
    intro l p q hpq i hi h1 h2
    induction l with
    | nil => exact nomatch hi
    | cons a l ih =>
      cases hi with
      | head => simpa [List.filter_cons, h1, h2] using Nat.lt_succ_of_le (mono l p q hpq)
      | tail _ hi =>
        have ih := ih hi
        by_cases hp : p a
        · simpa [List.filter_cons, hp, hpq a hp] using ih
        · by_cases hq : q a
          · simpa [List.filter_cons, hp, hq] using Nat.lt_succ_of_lt ih
          · simpa [List.filter_cons, hp, hq] using ih
  have : ∀ n x, C x → c x < n → ∃ y, C y ∧ (∀ i, F y i → F x i) ∧
      ∀ z, C z → (∀ i, F z i → F y i) → ∀ i, F y i → F z i := by
    intro n
    induction n with
    | zero => exact fun x _ h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro x hx hn
      by_cases h : ∀ z, C z → (∀ i, F z i → F x i) → ∀ i, F x i → F z i
      · exact ⟨x, hx, fun _ h => h, h⟩
      · obtain ⟨z, hz, h1, i, h2, h3⟩ : ∃ z, C z ∧ (∀ i, F z i → F x i) ∧ ∃ i, F x i ∧ ¬ F z i := by
          refine Classical.byContradiction fun hc => h fun z hz h1 i h2 => Classical.byContradiction fun h3 =>
            hc ⟨z, hz, h1, i, h2, h3⟩
        obtain ⟨y, hy, h4, h5⟩ := ih z hz (Nat.lt_of_lt_of_le (strict l _ _ h1 i (hl i) h2 h3) (Nat.le_of_lt_succ hn))
        exact ⟨y, hy, fun i hi => h1 i (h4 i hi), h5⟩
  exact this _ x hx (Nat.lt_succ_self _)

/-- Grzegorczyk's axiom is true everywhere. -/
theorem grz_true (a : MFml) (w : Wo) (g : Nat → El) (K : Nat) (hg : Ok w g K) : Sat (grz a) w g := by
  obtain ⟨I, P, hI, hP⟩ := determined a
  intro h
  refine Classical.not_not.1 fun hn => ?_
  -- Choose a world above where `a` is false, such that as few members as possible occur.
  obtain ⟨v, ⟨hv, hva⟩, _, hmin⟩ := shrink hI (fun v : Wo => Oc P v g) (fun v => Sub w v ∧ ¬ Sat a v g) w ⟨fun _ h => h, hn⟩
  obtain ⟨K1, _, hgv⟩ := hg.sub hv
  refine hva (h v hv fun u hu hua z hz => Classical.not_not.1 fun hza => ?_)
  obtain ⟨K2, _, hgu⟩ := hgv.sub hu
  obtain ⟨K3, _, hgz⟩ := hgu.sub hz
  have hvz : Sub v z := fun o ho => hu o (hz o ho)
  have h1 := hmin z ⟨fun o ho => hv o (hvz o ho), hza⟩ fun i hi => oc_sub P hgv hvz hi
  exact hza (hP u g K2 z g K3 hgu hgz (fun i => ⟨fun hi => h1 i (oc_sub P hgv hu hi), fun hi => oc_sub P hgu hz hi⟩) hua)

/-- **Theorem.** For formulas without `∨` the translation into `QGrz` is faithful. -/
theorem no_or {a : IFml} (ha : OrFree a) : QGrz (T a) ↔ QInt a := by
  refine ⟨fun h => World.complete fun u e he => ?_, qgrz_of_qint⟩
  -- All paths that start at `u`.
  let w : Wo := {
    S := fun o => Asc o ∧ (o 0).1 = u
    asc := fun _ h => h.1
    fin := ⟨0, fun o o' ho' hoo h => ⟨ho', by rw [← hoo 0 (Nat.le_refl 0)]; exact h.2⟩⟩
    ne := ⟨fun _ => (u, fun _ => 0), fun _ => Le.refl _, rfl⟩ }
  have hg : Ok w (fun i _ => e i) 0 := ⟨fun o o' ho' hoo h => ⟨ho', by rw [← hoo 0 (Nat.le_refl 0)]; exact h.2⟩,
    fun i => ⟨fun _ _ _ => rfl, fun o ho => by rw [ho.2]; exact he i⟩⟩
  have h1 := sat_of_prf (by rintro _ ⟨b, rfl⟩ w g K hg; exact grz_true b w g K hg) h w _ 0 hg
  exact (truth a ha w _ 0 hg).1 h1 (fun _ => (u, fun _ => 0)) ⟨fun _ => Le.refl _, rfl⟩

end NoOr

end QGrzCompanion
