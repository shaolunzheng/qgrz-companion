import QGrzCompanion.Henkin
import QGrzCompanion.Kripke

/-!
# `QLKur` is a modal companion of `QInt`

The canonical model of `QInt` consists of all prime theories over countable sets of
individuals. It has two properties.

* A translated formula `T a` is true at a world if and only if the theory contains `a`.
* The union of an ascending chain of worlds is again a world.

By the second property the model validates the axiom `□∀x◇□a → ◇∀xa`. So the logic `QLKur`,
which is `QS4` with this axiom, does not prove `T a` unless `QInt` proves `a`.
-/

namespace QGrzCompanion

open IFml

/-! ## Pairs of numbers -/

/-- A list of all pairs of numbers. -/
def unp : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 => match unp n with
    | (0, b) => (b + 1, 0)
    | (a + 1, b) => (a, b + 1)

theorem unp_surj (a b : Nat) : ∃ n, unp n = (a, b) := by
  -- Induction on the sum, and then on the second entry.
  have h : ∀ s b, b ≤ s → ∃ n, unp n = (s - b, b) := by
    intro s
    induction s with
    | zero => intro b hb; exact ⟨0, by simp [unp, Nat.le_zero.1 hb]⟩
    | succ s ih =>
      intro b
      induction b with
      | zero =>
        intro _
        obtain ⟨n, hn⟩ := ih s (Nat.le_refl _)
        exact ⟨n + 1, by simp [unp, hn]⟩
      | succ b ihb =>
        intro hb
        obtain ⟨n, hn⟩ := ihb (by omega)
        have e : s + 1 - b = (s - b) + 1 := by omega
        rw [e] at hn
        refine ⟨n + 1, ?_⟩
        have e' : s + 1 - (b + 1) = s - b := by omega
        simp [unp, hn, e']
  have := h (a + b) b (by omega)
  simpa using this

/-! ## Worlds -/

/-- The individuals. What matters is that this type is uncountable. -/
abbrev U := Nat → Nat

/-- A world: a prime theory over a countable set of individuals. `S a g` says that the theory
contains the formula that arises from `a` by putting the individual `g n` for the variable
`n`. -/
structure World where
  D : U → Prop
  S : IFml → (Nat → U) → Prop
  enum : Nat → U
  enum_iff : ∀ u, D u ↔ ∃ n, enum n = u
  loc : ∀ a {g h : Nat → U}, (∀ n, Free n a → g n = h n) → S a g → S a h
  ren : ∀ a (f : Nat → Nat) (g : Nat → U), S (a.ren f) g ↔ S a fun n => g (f n)
  thm : ∀ {a} (g : Nat → U), (∀ n, D (g n)) → QInt a → S a g
  mp : ∀ {a b} {g : Nat → U}, (∀ n, D (g n)) → S (.imp a b) g → S a g → S b g
  bot : ∀ {g : Nat → U}, (∀ n, D (g n)) → ¬ S .bot g
  or : ∀ {a b} {g : Nat → U}, (∀ n, D (g n)) → S (.or a b) g → S a g ∨ S b g
  ex : ∀ {a} {g : Nat → U}, (∀ n, D (g n)) → S (.ex a) g → ∃ d, D d ∧ S a (cons d g)

namespace World

/-- All values of the assignment are individuals of the world. -/
def Good (w : World) (g : Nat → U) : Prop := ∀ n, w.D (g n)

theorem Good.cons {w : World} {g : Nat → U} (hg : w.Good g) {d : U} (hd : w.D d) :
    w.Good (cons d g) := fun n => by cases n with
  | zero => exact hd
  | succ n => exact hg n

theorem enum_mem (w : World) (n : Nat) : w.D (w.enum n) := (w.enum_iff _).2 ⟨n, rfl⟩

/-- The order of the canonical model is inclusion. -/
structure Le (w v : World) : Prop where
  dom : ∀ u, w.D u → v.D u
  thy : ∀ a g, w.Good g → w.S a g → v.S a g

theorem Le.refl (w : World) : Le w w := ⟨fun _ h => h, fun _ _ _ h => h⟩

theorem Le.good {w v : World} (h : Le w v) {g : Nat → U} (hg : w.Good g) : v.Good g :=
  fun n => h.dom _ (hg n)

theorem Le.trans {w v u : World} (h1 : Le w v) (h2 : Le v u) : Le w u :=
  ⟨fun x hx => h2.dom x (h1.dom x hx), fun a g hg h => h2.thy a g (h1.good hg) (h1.thy a g hg h)⟩

/-- Only the values of the free variables matter. -/
theorem Le.thy' {w v : World} (h : Le w v) (a : IFml) (g : Nat → U) (hg : ∀ n, Free n a → w.D (g n))
    (ha : w.S a g) : v.S a g := by
  classical
  let g' : Nat → U := fun n => if w.D (g n) then g n else w.enum 0
  have e : ∀ n, Free n a → g n = g' n := fun n hn => by simp [g', hg n hn]
  have hg' : w.Good g' := fun n => by
    by_cases c : w.D (g n)
    · simp [g', c]
    · simp [g', c, w.enum_mem 0]
  exact v.loc a (fun n hn => (e n hn).symm) (h.thy a g' hg' (w.loc a e ha))

/-! ## Unions of chains -/

/-- The union of an ascending chain of worlds. -/
def union (w : Nat → World) (hw : ∀ i, Le (w i) (w (i + 1))) : World := by
  have mono : ∀ {i j}, i ≤ j → Le (w i) (w j) := fun {i j} h => by
    induction h with
    | refl => exact Le.refl _
    | step _ ih => exact ih.trans (hw _)
  -- Finitely many individuals lie in a common world of the chain.
  have common : ∀ (a : IFml) (g : Nat → U), (∀ n, ∃ i, (w i).D (g n)) →
      ∃ i, ∀ n, Free n a → (w i).D (g n) := fun a g hg => by
    obtain ⟨N, hN⟩ := bound a
    have : ∃ i, ∀ n, n < N → (w i).D (g n) := by
      clear hN
      induction N with
      | zero => exact ⟨0, fun _ h => absurd h (Nat.not_lt_zero _)⟩
      | succ N ih =>
        obtain ⟨i, hi⟩ := ih; obtain ⟨j, hj⟩ := hg N
        refine ⟨i + j, fun n hn => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h | rfl
        · exact (mono (by omega)).dom _ (hi n h)
        · exact (mono (by omega)).dom _ hj
    exact this.imp fun i hi n hn => hi n (hN n hn)
  let S : IFml → (Nat → U) → Prop := fun a g => ∃ i, (∀ n, Free n a → (w i).D (g n)) ∧ (w i).S a g
  -- A formula of the union may be read in every later world of the chain.
  have up : ∀ {a g i j}, i ≤ j → (∀ n, Free n a → (w i).D (g n)) → (w i).S a g → (w j).S a g :=
    fun h hg ha => (mono h).thy' _ _ hg ha
  -- Change an assignment outside the free variables so that all its values lie in one world.
  have clip : ∀ (a : IFml) (g : Nat → U) i, (∀ n, Free n a → (w i).D (g n)) →
      ∃ g', (w i).Good g' ∧ ∀ n, Free n a → g n = g' n := fun a g i hg => by
    classical
    refine ⟨fun n => if (w i).D (g n) then g n else (w i).enum 0, fun n => ?_, fun n hn => by simp [hg n hn]⟩
    by_cases c : (w i).D (g n)
    · simp [c]
    · simp [c, (w i).enum_mem 0]
  exact
  { D := fun u => ∃ i, (w i).D u
    S := S
    enum := fun n => (w (unp n).1).enum (unp n).2
    enum_iff := fun u => by
      constructor
      · rintro ⟨i, hi⟩
        obtain ⟨n, hn⟩ := ((w i).enum_iff u).1 hi
        obtain ⟨m, hm⟩ := unp_surj i n
        exact ⟨m, by rw [hm]; exact hn⟩
      · rintro ⟨n, rfl⟩; exact ⟨_, (w _).enum_mem _⟩
    loc := fun a g h e ⟨i, hi, ha⟩ =>
      ⟨i, fun n hn => e n hn ▸ hi n hn, (w i).loc a e ha⟩
    ren := fun a f g => by
      constructor
      · rintro ⟨i, hi, ha⟩
        exact ⟨i, fun n hn => hi _ (free_ren' a hn), ((w i).ren a f g).1 ha⟩
      · rintro ⟨i, hi, ha⟩
        refine ⟨i, fun m hm => ?_, ((w i).ren a f g).2 ha⟩
        obtain ⟨n, hn, rfl⟩ := free_ren a hm
        exact hi n hn
    thm := fun {a} g hg h => by
      obtain ⟨i, hi⟩ := common a g hg
      obtain ⟨g', hg', e⟩ := clip a g i hi
      exact ⟨i, hi, (w i).loc a (fun n hn => (e n hn).symm) ((w i).thm g' hg' h)⟩
    mp := fun {a b g} hg ⟨i, hi, hab⟩ ⟨j, hj, ha⟩ => by
      have h1 : ∀ n, Free n (.imp a b) → (w (i + j)).D (g n) := fun n hn =>
        (mono (by omega)).dom _ (hi n hn)
      obtain ⟨g', hg', e⟩ := clip (.imp a b) g (i + j) h1
      have hab' := (w (i + j)).loc _ e (up (by omega) hi hab)
      have ha' := (w (i + j)).loc a (fun n hn => e n (.inl hn)) (up (Nat.le_add_left _ _) hj ha)
      exact ⟨i + j, fun n hn => h1 n (.inr hn),
        (w (i + j)).loc b (fun n hn => (e n (.inr hn)).symm) ((w (i + j)).mp hg' hab' ha')⟩
    bot := fun {g} _ ⟨i, _, h⟩ =>
      (w i).bot (g := fun _ => (w i).enum 0) (fun _ => (w i).enum_mem 0)
        ((w i).loc .bot (fun _ h => h.elim) h)
    or := fun {a b g} _ ⟨i, hi, h⟩ => by
      obtain ⟨g', hg', e⟩ := clip (.or a b) g i hi
      rcases (w i).or hg' ((w i).loc _ e h) with h | h
      · exact .inl ⟨i, fun n hn => hi n (.inl hn), (w i).loc a (fun n hn => (e n (.inl hn)).symm) h⟩
      · exact .inr ⟨i, fun n hn => hi n (.inr hn), (w i).loc b (fun n hn => (e n (.inr hn)).symm) h⟩
    ex := fun {a g} _ ⟨i, hi, h⟩ => by
      obtain ⟨g', hg', e⟩ := clip (.ex a) g i hi
      obtain ⟨d, hd, h⟩ := (w i).ex hg' ((w i).loc _ e h)
      refine ⟨d, ⟨i, hd⟩, i, fun n hn => ?_, (w i).loc a (fun n hn => ?_) h⟩
      · cases n with
        | zero => exact hd
        | succ n => exact hi n hn
      · cases n with
        | zero => rfl
        | succ n => exact (e n hn).symm }

theorem le_union (w : Nat → World) (hw : ∀ i, Le (w i) (w (i + 1))) (i : Nat) :
    Le (w i) (union w hw) :=
  ⟨fun _ hu => ⟨i, hu⟩, fun _ _ hg ha => ⟨i, fun n _ => hg n, ha⟩⟩

theorem mem_union {w : Nat → World} {hw : ∀ i, Le (w i) (w (i + 1))} {u : U}
    (h : (union w hw).D u) : ∃ i, (w i).D u := h

/-! ## Extending a world

The variable `2n` stands for the individual with number `n` of the given world, and the odd
variables stand for new individuals. -/

/-- Infinitely many individuals outside a given world (Cantor's diagonal argument). -/
def fresh (w : World) (k : Nat) : U := fun n => w.enum n n + 1 + if n = 0 then k else 0

theorem fresh_not_mem (w : World) (k : Nat) : ¬ w.D (w.fresh k) := fun h => by
  obtain ⟨n, hn⟩ := (w.enum_iff _).1 h
  have := congrFun hn n
  simp only [fresh] at this
  omega

theorem fresh_inj (w : World) {k l : Nat} (h : w.fresh k = w.fresh l) : k = l := by
  have := congrFun h 0
  simp only [fresh, ite_true] at this
  omega

open Classical in
/-- The variable that stands for an individual. -/
noncomputable def code (w : World) (u : U) : Nat :=
  if h : ∃ n, w.enum n = u then 2 * h.choose
  else if h : ∃ k, w.fresh k = u then 2 * h.choose + 1 else 1

theorem code_mem (w : World) {u : U} (h : w.D u) : ∃ n, w.enum n = u ∧ w.code u = 2 * n := by
  have h' : ∃ n, w.enum n = u := (w.enum_iff u).1 h
  exact ⟨h'.choose, h'.choose_spec, by simp [code, h']⟩

theorem code_fresh (w : World) (k : Nat) : w.code (w.fresh k) = 2 * k + 1 := by
  have h : ¬ ∃ n, w.enum n = w.fresh k := fun h => w.fresh_not_mem k ((w.enum_iff _).2 h)
  have h' : ∃ l, w.fresh l = w.fresh k := ⟨k, rfl⟩
  have e := w.fresh_inj h'.choose_spec
  simp only [code, h, h', dite_true, dite_false, e]

/-- The theory of a world, written with the even variables. -/
def base (w : World) (x : IFml) : Prop := ∃ a, w.S a w.enum ∧ x = a.ren fun n => 2 * n

theorem base_odd (w : World) : ∀ x, w.base x → ∀ k, ¬ Free (2 * k + 1) x := by
  rintro _ ⟨a, _, rfl⟩ k h
  obtain ⟨n, _, e⟩ := free_ren a h
  omega

/-- Consequences of the theory belong to the theory. -/
theorem of_base (w : World) {a : IFml} {g : Nat → U} (hg : w.Good g) {G : List IFml}
    (hG : ∀ x, x ∈ G → w.base x) (h : IDer G (a.ren fun n => w.code (g n))) : w.S a g := by
  have h1 : ∀ {b}, IDer (G.map (IFml.ren fun n => n / 2)) b → w.S b w.enum := fun h => by
    induction h with
    | hyp h =>
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
      obtain ⟨b, hb, rfl⟩ := hG x hx
      have e : (b.ren fun n => 2 * n).ren (fun n => n / 2) = b := by
        rw [ren_ren]
        exact (ren_congr b fun n _ => by show 2 * n / 2 = n; omega).trans (ren_id b)
      rwa [e]
    | thm h => exact w.thm _ w.enum_mem h
    | mp _ _ ih1 ih2 => exact w.mp w.enum_mem ih1 ih2
  have h2 := h1 (h.ren fun n => n / 2)
  rw [ren_ren, w.ren] at h2
  refine w.loc a (fun n _ => ?_) h2
  obtain ⟨m, hm, e⟩ := w.code_mem (hg n)
  show w.enum (w.code (g n) / 2) = g n
  rw [e, ← hm]; congr 1; omega

/-- **The extension lemma.** If the theory of `w` and `L` do not derive `c`, then some world
above `w` contains `L`, but not `c`. It also contains a new individual. -/
theorem extend (w : World) (L : List IFml) (c : IFml) (h : Con w.base c L) :
    ∃ v, Le w v ∧ v.D (w.fresh 0) ∧
      (∀ a (g : Nat → U), a.ren (fun n => w.code (g n)) ∈ L → v.S a g) ∧
      ∀ a (g : Nat → U), a.ren (fun n => w.code (g n)) = c → ¬ v.S a g := by
  obtain ⟨P, hS, hL, hc, hcn, hor, hex⟩ := exists_prime w.base_odd L h
  let v : World :=
  { D := fun u => w.D u ∨ ∃ k, w.fresh k = u
    S := fun a g => P (a.ren fun n => w.code (g n))
    enum := fun n => if n % 2 = 0 then w.enum (n / 2) else w.fresh (n / 2)
    enum_iff := fun u => by
      constructor
      · rintro (h | ⟨k, rfl⟩)
        · obtain ⟨n, rfl⟩ := (w.enum_iff u).1 h
          exact ⟨2 * n, by simp⟩
        · refine ⟨2 * k + 1, ?_⟩
          have e1 : (2 * k + 1) % 2 = 1 := by omega
          have e2 : (2 * k + 1) / 2 = k := by omega
          simp [e1, e2]
      · rintro ⟨n, rfl⟩
        by_cases e : n % 2 = 0
        · simp only [e, ite_true]; exact .inl (w.enum_mem _)
        · simp only [e, ite_false]; exact .inr ⟨_, rfl⟩
    loc := fun a g h e ha => by
      rwa [← ren_congr a (f := fun n => w.code (g n)) fun n hn => congrArg w.code (e n hn)]
    ren := fun a f g => by rw [ren_ren]
    thm := fun g _ h => hcn _ (.thm (qint_ren h _))
    mp := fun _ hab ha => hcn _ (.mp (.hyp hab) (.hyp ha))
    bot := fun _ h => hc (hcn _ (.mp (.thm (.botE c)) (.hyp h)))
    or := fun _ h => hor _ _ h
    ex := fun {a g} _ h => by
      obtain ⟨k, hk⟩ := hex _ h
      refine ⟨w.fresh k, .inr ⟨k, rfl⟩, ?_⟩
      show P (a.ren fun n => w.code (cons (w.fresh k) g n))
      rw [ren_ren] at hk
      rwa [ren_congr a (h := fun n => inst (2 * k + 1) (up (fun n => w.code (g n)) n)) fun n _ => ?_]
      cases n with
      | zero => exact w.code_fresh k
      | succ n => rfl }
  refine ⟨v, ⟨fun u h => .inl h, fun a g hg ha => hS _ ?_⟩, .inr ⟨0, rfl⟩, fun a g h => hL _ h,
    fun a g e h => hc (e ▸ h)⟩
  -- The theory of `w` is contained in the new one.
  have hs : ∀ n, ∃ m, w.enum m = g n ∧ w.code (g n) = 2 * m := fun n => w.code_mem (hg n)
  refine ⟨a.ren fun n => (hs n).choose, (w.ren _ _ _).2 (w.loc a (fun n _ => ?_) ha), ?_⟩
  · exact (hs n).choose_spec.1.symm
  · rw [ren_ren]; exact ren_congr a fun n _ => (hs n).choose_spec.2

/-- If the theory does not contain `a → b`, then some world above contains `a`, but not `b`. -/
theorem not_imp (w : World) {a b : IFml} {g : Nat → U} (hg : w.Good g) (h : ¬ w.S (.imp a b) g) :
    ∃ v, Le w v ∧ v.S a g ∧ ¬ v.S b g := by
  obtain ⟨v, hv, _, h1, h2⟩ := w.extend [a.ren fun n => w.code (g n)] (b.ren fun n => w.code (g n))
    fun hc => h <| by
      obtain ⟨G, hG, hd⟩ := Cn.split (a := a.ren fun n => w.code (g n)) (S := w.base)
        (hc.mono fun x hx => hx.imp_left List.mem_singleton.1)
      exact w.of_base hg hG hd.intro
  exact ⟨v, hv, h1 a g (.head _), h2 b g rfl⟩

/-- If the theory does not contain `∀x a`, then some world above contains an individual that
does not have the property `a` there. -/
theorem not_all (w : World) {a : IFml} {g : Nat → U} (hg : w.Good g) (h : ¬ w.S (.all a) g) :
    ∃ v, Le w v ∧ ∃ d, v.D d ∧ ¬ v.S a (cons d g) := by
  let a' := a.ren (up fun n => w.code (g n))
  obtain ⟨v, hv, h0, _, h2⟩ := w.extend [] (a'.ren (inst 1)) fun ⟨G, hG, hd⟩ => h <| by
    have hG' : ∀ x, x ∈ G → w.base x := fun x hx => (hG x hx).resolve_left (by simp)
    refine w.of_base hg hG' (IDer.genFresh (v := 1) (fun x hx => w.base_odd x (hG' x hx) 0) ?_ hd)
    intro hf
    obtain ⟨n, _, e⟩ := free_ren (.all a) (f := fun n => w.code (g n)) hf
    obtain ⟨m, _, e'⟩ := w.code_mem (hg n)
    omega
  refine ⟨v, hv, _, h0, h2 a _ ?_⟩
  rw [ren_ren]
  refine ren_congr a fun n _ => ?_
  cases n with
  | zero => exact w.code_fresh 0
  | succ n => rfl

/-! ## The canonical model as a model of `QS4` -/

/-- Truth of a modal formula at a world. -/
def Sat : MFml → World → (Nat → U) → Prop
  | .atom p xs, w, g => w.S (.atom p xs) g
  | .bot, _, _ => False
  | .and a b, w, g => Sat a w g ∧ Sat b w g
  | .or a b, w, g => Sat a w g ∨ Sat b w g
  | .imp a b, w, g => Sat a w g → Sat b w g
  | .all a, w, g => ∀ d, w.D d → Sat a w (cons d g)
  | .ex a, w, g => ∃ d, w.D d ∧ Sat a w (cons d g)
  | .box a, w, g => ∀ v, Le w v → Sat a v g

theorem sat_ren : ∀ (a : MFml) (f : Nat → Nat) (w : World) (g : Nat → U),
    Sat (a.ren f) w g ↔ Sat a w fun n => g (f n)
  | .atom p xs, f, w, g => w.ren (.atom p xs) f g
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

/-- **Soundness.** If the extra axioms are true everywhere, then all theorems are. -/
theorem sat_of_prf {Ax : MFml → Prop} (hAx : ∀ a, Ax a → ∀ w g, Good w g → Sat a w g) {a : MFml}
    (h : MPrf Ax a) : ∀ w g, Good w g → Sat a w g := by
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
  | nec _ ih => exact fun w g hg v hv => ih v g (hv.good hg)

/-- Derive a formula of the theory by a theorem of `QInt`, read at `d, g 0, g 1, …`. -/
theorem S_mp1 (w : World) {a b : IFml} {g : Nat → U} (hg : w.Good g) (h : QInt (.imp a b))
    (ha : w.S a g) : w.S b g := w.mp hg (w.thm g hg h) ha

/-- **The truth lemma.** The translation of `a` is true at `w` if and only if the theory of `w`
contains `a`. -/
theorem sat_T : ∀ (a : IFml) (w : World) (g : Nat → U), Good w g → (Sat (T a) w g ↔ w.S a g)
  | .atom p xs, w, g, hg => ⟨fun h => h w (Le.refl w), fun h v hv => hv.thy _ g hg h⟩
  | .bot, w, g, hg => ⟨fun h => h.elim, fun h => w.bot hg h⟩
  | .and a b, w, g, hg => by
      refine (and_congr (sat_T a w g hg) (sat_T b w g hg)).trans ⟨fun h => ?_, fun h => ?_⟩
      · exact w.mp hg (w.S_mp1 hg (.andI a b) h.1) h.2
      · exact ⟨w.S_mp1 hg (.andL a b) h, w.S_mp1 hg (.andR a b) h⟩
  | .or a b, w, g, hg => by
      refine (or_congr (sat_T a w g hg) (sat_T b w g hg)).trans ⟨fun h => ?_, w.or hg⟩
      exact h.elim (w.S_mp1 hg (.orL a b)) (w.S_mp1 hg (.orR a b))
  | .imp a b, w, g, hg => by
      constructor
      · refine fun h => Classical.not_not.1 fun hn => ?_
        obtain ⟨v, hv, ha, hb⟩ := w.not_imp hg hn
        exact hb ((sat_T b v g (hv.good hg)).1 (h v hv ((sat_T a v g (hv.good hg)).2 ha)))
      · exact fun h v hv ha => (sat_T b v g (hv.good hg)).2
          (v.mp (hv.good hg) (hv.thy _ g hg h) ((sat_T a v g (hv.good hg)).1 ha))
  | .all a, w, g, hg => by
      constructor
      · refine fun h => Classical.not_not.1 fun hn => ?_
        obtain ⟨v, hv, d, hd, ha⟩ := w.not_all hg hn
        exact ha ((sat_T a v _ ((hv.good hg).cons hd)).1 (h v hv d hd))
      · intro h v hv d hd
        have hg' := (hv.good hg).cons hd
        refine (sat_T a v _ hg').2 ?_
        have h1 := v.S_mp1 (g := cons d g) hg' (.allE (a.ren (up Nat.succ)) 0)
          ((v.ren (.all a) Nat.succ (cons d g)).2 (hv.thy _ g hg h))
        rwa [ren_up_inst] at h1
  | .ex a, w, g, hg => by
      constructor
      · rintro ⟨d, hd, h⟩
        have hg' := hg.cons hd
        have h1 := (sat_T a w _ hg').1 h
        have h2 : QInt (.imp a ((IFml.ex a).ren Nat.succ)) := by
          have := IPrf.exI (Ax := fun _ => False) (a.ren (up Nat.succ)) 0
          rwa [ren_up_inst] at this
        exact (w.ren (.ex a) Nat.succ (cons d g)).1 (w.S_mp1 hg' h2 h1)
      · intro h
        obtain ⟨d, hd, h⟩ := w.ex hg h
        exact ⟨d, hd, (sat_T a w _ (hg.cons hd)).2 h⟩

/-- **Completeness.** A formula that belongs to all worlds is a theorem of `QInt`. -/
theorem complete {a : IFml} (h : ∀ w g, Good w g → w.S a g) : QInt a := by
  refine Classical.not_not.1 fun hn => ?_
  -- The theorems of `QInt` do not derive `a`. The even variables are the individuals.
  let S : IFml → Prop := fun _ => False
  have hcon : Con S (a.ren fun n => 2 * n) [] := by
    rintro ⟨G, hG, hd⟩
    cases G with
    | nil =>
      have h1 := qint_ren hd.closed fun n => n / 2
      rw [ren_ren, ren_congr a (h := fun n => n) fun n _ => by show 2 * n / 2 = n; omega, ren_id] at h1
      exact hn h1
    | cons x G => exact (hG x (.head _)).elim (fun h => nomatch h) id
  obtain ⟨P, _, _, hc, hcn, hor, hex⟩ := exists_prime (S := S) (fun _ h => h.elim) [] hcon
  -- Number the individuals by the constant functions.
  let w : World :=
  { D := fun u => ∃ n : Nat, (fun _ => n) = u
    S := fun a g => P (a.ren fun n => g n 0)
    enum := fun n _ => n
    enum_iff := fun u => Iff.rfl
    loc := fun a g h e ha => by
      rwa [← ren_congr a (f := fun n => g n 0) fun n hn => congrFun (e n hn) 0]
    ren := fun a f g => by rw [ren_ren]
    thm := fun g _ h => hcn _ (.thm (qint_ren h _))
    mp := fun _ hab ha => hcn _ (.mp (.hyp hab) (.hyp ha))
    bot := fun _ h => hc (hcn _ (.mp (.thm (.botE _)) (.hyp h)))
    or := fun _ h => hor _ _ h
    ex := fun {a g} _ h => by
      obtain ⟨k, hk⟩ := hex _ h
      refine ⟨fun _ => 2 * k + 1, ⟨_, rfl⟩, ?_⟩
      rw [ren_ren] at hk
      show P (a.ren fun n => cons (fun _ => 2 * k + 1) g n 0)
      rwa [ren_congr a (h := fun n => inst (2 * k + 1) (up (fun n => g n 0) n)) fun n _ => ?_]
      cases n <;> rfl }
  exact hc (h w (fun n _ => 2 * n) fun n => ⟨_, rfl⟩)

/-! ## The axiom of `QLKur` -/

/-- `◇a` -/
theorem sat_dia {a : MFml} {w : World} {g : Nat → U} :
    Sat (.neg (.box (.neg a))) w g ↔ ∃ v, Le w v ∧ Sat a v g := by
  constructor
  · refine fun h => Classical.not_not.1 fun hn => h fun v hv ha => hn ⟨v, hv, ha⟩
  · exact fun ⟨v, hv, ha⟩ h => h v hv ha

/-- **The main property of the canonical model.** Suppose that at all worlds above `w` every
individual can get the property `a` for ever. Then some world above `w` has only individuals
with this property. -/
theorem sat_lkur {a : MFml} {w : World} {g : Nat → U}
    (h : Sat (.box (.all (.neg (.box (.neg (.box a)))))) w g) :
    ∃ v, Le w v ∧ ∀ d, v.D d → Sat a v (cons d g) := by
  -- Every world `v` above `w` has a world above it where all individuals of `v` have `a` for ever.
  have h1 : ∀ v : {v // Le w v}, ∃ v' : {v // Le w v}, Le v.1 v'.1 ∧
      ∀ d, v.1.D d → Sat (.box a) v'.1 (cons d g) := by
    rintro ⟨v, hv⟩
    have hs : ∀ (n : Nat) (u : {u // Le v u}), ∃ u' : {u // Le v u}, Le u.1 u'.1 ∧
        Sat (.box a) u'.1 (cons (v.enum n) g) := fun n u => by
      obtain ⟨u', hu', ha⟩ := sat_dia.1 (h u.1 (hv.trans u.2) _ (u.2.dom _ (v.enum_mem n)))
      exact ⟨⟨u', u.2.trans hu'⟩, hu', ha⟩
    let c : Nat → {u // Le v u} := fun n => Nat.rec ⟨v, Le.refl v⟩ (fun n u => (hs n u).choose) n
    have hc : ∀ n, Le (c n).1 (c (n + 1)).1 := fun n => (hs n (c n)).choose_spec.1
    have hv' : Le v (union (fun n => (c n).1) hc) := le_union (fun n => (c n).1) hc 0
    refine ⟨⟨_, hv.trans hv'⟩, hv', fun d hd => ?_⟩
    obtain ⟨n, rfl⟩ := (v.enum_iff d).1 hd
    exact fun u hu => (hs n (c n)).choose_spec.2 u ((le_union (fun n => (c n).1) hc (n + 1)).trans hu)
  -- Repeat this, and take the union.
  let c : Nat → {v // Le w v} := fun n => Nat.rec ⟨w, Le.refl w⟩ (fun _ v => (h1 v).choose) n
  have hc : ∀ n, Le (c n).1 (c (n + 1)).1 := fun n => (h1 (c n)).choose_spec.1
  refine ⟨union (fun n => (c n).1) hc, le_union (fun n => (c n).1) hc 0, fun d hd => ?_⟩
  obtain ⟨n, hn⟩ := mem_union hd
  exact (h1 (c n)).choose_spec.2 d hn _ (le_union (fun n => (c n).1) hc (n + 1))

end World

/-- The axiom `□∀x◇□a → ◇∀x a`, with `◇ = ¬□¬`. -/
def lkur (a : MFml) : MFml :=
  .imp (.box (.all (.neg (.box (.neg (.box a)))))) (.neg (.box (.neg (.all a))))

/-- The logic `QLKur`: `QS4` with the axiom `□∀x◇□a → ◇∀x a` for all modal formulas `a`. -/
def QLKur : MFml → Prop := MPrf fun b => ∃ a, b = lkur a

/-- If `QLKur` proves the translation of `a`, then `QInt` proves `a`. -/
theorem qint_of_qlkur {a : IFml} (h : QLKur (T a)) : QInt a := by
  refine World.complete fun w g hg => (World.sat_T a w g hg).1 (World.sat_of_prf ?_ h w g hg)
  rintro _ ⟨b, rfl⟩ w g _ h
  obtain ⟨v, hv, hb⟩ := World.sat_lkur h
  exact World.sat_dia.2 ⟨v, hv, hb⟩

/-- **`QLKur` is a modal companion of `QInt`.** -/
theorem qlkur_companion : IsModalCompanion QLKur QInt :=
  fun _ => ⟨fun h => (qs4_of_qint h).mono fun _ h => h.elim, qint_of_qlkur⟩

/-- The theorem of Rasiowa and Sikorski: `QS4` is a modal companion of `QInt`. -/
theorem qs4_companion : IsModalCompanion QS4 QInt :=
  fun _ => ⟨qs4_of_qint, fun h => qint_of_qlkur (h.mono fun _ h => h.elim)⟩

end QGrzCompanion
