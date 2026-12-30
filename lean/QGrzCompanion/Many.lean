import QGrzCompanion.Chain
import QGrzCompanion.Monadic

/-!
# There are infinitely many maximal modal companions of `MIPC`

This file is about formulas with one individual variable, as `Monadic.lean`. For `k ≥ 1` let
`Lk k` be the logic of the following frames. Take a finite partially ordered frame `F`. Replace
every final world `K` by all worlds `S ⊆ K` that contain all maximal points of `K` and at most
`k` other points. The copies of a point belong to the same cluster.

* All these logics are modal companions of `MIPC` (`lk_companion`).
* For `k < j` no modal companion contains both `Lk k` and `Lk j` (`incompatible`).
* Every modal companion is contained in a maximal one (`exists_maximal`).

So there are infinitely many maximal modal companions (`theorem9`).
-/

namespace Monadic

open QGrzCompanion (unp unp_surj)

/-! ## Modal companions -/

/-- `M` is a modal logic: it contains the axioms of `MS4`, and it is closed under the rules
and under substitution. -/
structure Logic (M : Fml → Prop) : Prop where
  k : ∀ a b, M (.imp a (.imp b a))
  s : ∀ a b c, M (.imp (.imp a (.imp b c)) (.imp (.imp a b) (.imp a c)))
  andI : ∀ a b, M (.imp a (.imp b (.and a b)))
  andL : ∀ a b, M (.imp (.and a b) a)
  andR : ∀ a b, M (.imp (.and a b) b)
  orL : ∀ a b, M (.imp a (.or a b))
  orR : ∀ a b, M (.imp b (.or a b))
  orE : ∀ a b c, M (.imp (.imp a c) (.imp (.imp b c) (.imp (.or a b) c)))
  dne : ∀ a, M (.imp (.neg (.neg a)) a)
  boxK : ∀ a b, M (.imp (.box (.imp a b)) (.imp (.box a) (.box b)))
  boxT : ∀ a, M (.imp (.box a) a)
  box4 : ∀ a, M (.imp (.box a) (.box (.box a)))
  allK : ∀ a b, M (.imp (.all (.imp a b)) (.imp (.all a) (.all b)))
  allT : ∀ a, M (.imp (.all a) a)
  all5 : ∀ a, M (.imp (.neg (.all a)) (.all (.neg (.all a))))
  comm : ∀ a, M (.imp (.box (.all a)) (.all (.box a)))
  mp : ∀ {a b}, M (.imp a b) → M a → M b
  box : ∀ {a}, M a → M (.box a)
  all : ∀ {a}, M a → M (.all a)
  subst : ∀ {a} (f : Nat → Fml), M a → M (a.subst f)

/-- `M` is a modal companion of `MIPC`. We use that `L0` is one: `L0 (T a)` holds if and only if
`MIPC` proves `a`. -/
structure Companion (M : Fml → Prop) : Prop where
  logic : Logic M
  iff : ∀ a : IFml, M (T a) ↔ L0 (T a)

/-- No proper extension of `M` is a modal companion of `MIPC`. -/
structure Maximal (M : Fml → Prop) : Prop where
  companion : Companion M
  max : ∀ N, Companion N → (∀ a, M a → N a) → ∀ a, N a → M a

/-! ## Frames -/

/-- A frame. The order need not be antisymmetric. -/
structure QFrame where
  W : Type
  R : W → W → Prop
  E : W → W → Prop
  refl : ∀ x, R x x
  trans : ∀ {x y z}, R x y → R y z → R x z
  erefl : ∀ x, E x x
  esymm : ∀ {x y}, E x y → E y x
  etrans : ∀ {x y z}, E x y → E y z → E x z
  comm : ∀ {x y z}, E x y → R y z → ∃ u, R x u ∧ E u z

/-- Truth at a point. -/
def QSat (G : QFrame) (V : Nat → G.W → Prop) : Fml → G.W → Prop
  | .atom p, x => V p x
  | .bot, _ => False
  | .and a b, x => QSat G V a x ∧ QSat G V b x
  | .or a b, x => QSat G V a x ∨ QSat G V b x
  | .imp a b, x => QSat G V a x → QSat G V b x
  | .box a, x => ∀ y, G.R x y → QSat G V a y
  | .all a, x => ∀ y, G.E x y → QSat G V a y

def QValid (G : QFrame) (a : Fml) : Prop := ∀ V x, QSat G V a x

section
variable {G : QFrame} {V : Nat → G.W → Prop}

theorem qsat_dia {a : Fml} {x : G.W} : QSat G V (.dia a) x ↔ ∃ y, G.R x y ∧ QSat G V a y :=
  ⟨fun h => Classical.byContradiction fun hn => h fun y hy ha => hn ⟨y, hy, ha⟩,
    fun ⟨y, hy, ha⟩ h => h y hy ha⟩

theorem qsat_ex {a : Fml} {x : G.W} : QSat G V (.ex a) x ↔ ∃ y, G.E x y ∧ QSat G V a y :=
  ⟨fun h => Classical.byContradiction fun hn => h fun y hy ha => hn ⟨y, hy, ha⟩,
    fun ⟨y, hy, ha⟩ h => h y hy ha⟩

theorem qsat_subst (f : Nat → Fml) : ∀ (a : Fml) (x : G.W),
    QSat G V (a.subst f) x ↔ QSat G (fun p => QSat G V (f p)) a x
  | .atom _, _ => Iff.rfl
  | .bot, _ => Iff.rfl
  | .and a b, x => and_congr (qsat_subst f a x) (qsat_subst f b x)
  | .or a b, x => or_congr (qsat_subst f a x) (qsat_subst f b x)
  | .imp a b, x => imp_congr (qsat_subst f a x) (qsat_subst f b x)
  | .box a, _ => forall_congr' fun y => imp_congr Iff.rfl (qsat_subst f a y)
  | .all a, _ => forall_congr' fun y => imp_congr Iff.rfl (qsat_subst f a y)

theorem qpersist : ∀ (a : IFml) {x y : G.W}, G.R x y → QSat G V (T a) x → QSat G V (T a) y
  | .atom _, _, _, h, H => fun z hz => H z (G.trans h hz)
  | .bot, _, _, _, H => H
  | .and a b, _, _, h, H => ⟨qpersist a h H.1, qpersist b h H.2⟩
  | .or a b, _, _, h, H => H.imp (qpersist a h) (qpersist b h)
  | .imp _ _, _, _, h, H => fun z hz => H z (G.trans h hz)
  | .all _, _, _, h, H => fun z hz => H z (G.trans h hz)
  | .ex a, _, _, h, H => by
      obtain ⟨z, hz, H⟩ := qsat_ex.1 H
      obtain ⟨u, hu, hy⟩ := G.comm (G.esymm hz) h
      exact qsat_ex.2 ⟨u, G.esymm hy, qpersist a hu H⟩
end

/-- The logic of a class of frames is a modal logic. -/
theorem logic_of_frames (C : QFrame → Prop) : Logic fun a => ∀ G, C G → QValid G a where
  k _ _ _ _ _ _ := fun ha _ => ha
  s _ _ _ _ _ _ _ := fun h1 h2 ha => h1 ha (h2 ha)
  andI _ _ _ _ _ _ := fun ha hb => ⟨ha, hb⟩
  andL _ _ _ _ _ _ := fun h => h.1
  andR _ _ _ _ _ _ := fun h => h.2
  orL _ _ _ _ _ _ := fun h => .inl h
  orR _ _ _ _ _ _ := fun h => .inr h
  orE _ _ _ _ _ _ _ := fun h1 h2 h => h.elim h1 h2
  dne _ _ _ _ _ := fun h => Classical.not_not.1 h
  boxK _ _ _ _ _ _ := fun h1 h2 y hy => h1 y hy (h2 y hy)
  boxT _ G _ _ x := fun h => h x (G.refl x)
  box4 _ G _ _ _ := fun h _ hy z hz => h z (G.trans hy hz)
  allK _ _ _ _ _ _ := fun h1 h2 y hy => h1 y hy (h2 y hy)
  allT _ G _ _ x := fun h => h x (G.erefl x)
  all5 _ G _ _ _ := fun h _ hy h' => h fun z hz => h' z (G.etrans (G.esymm hy) hz)
  comm _ G _ _ _ := fun h _ hy z hz => by
    obtain ⟨u, hu, huz⟩ := G.comm hy hz
    exact h u hu z huz
  mp h1 h2 G hG V x := h1 G hG V x (h2 G hG V x)
  box h G hG V _ := fun y _ => h G hG V y
  all h G hG V _ := fun y _ => h G hG V y
  subst f h G hG _ x := (qsat_subst f _ x).2 (h G hG _ x)

/-! ## The new frames -/

section
variable {F : Frame}

/-- `m` is a maximal point. -/
def Mx (F : Frame) (m : F.W) : Prop := ∀ z, F.R m z → z = m

/-- `S` is one of the worlds that replace the world of `x`. -/
structure Wd (F : Frame) (k : Nat) (x : F.W) (S : F.W → Prop) : Prop where
  sub : ∀ y, S y → F.E x y
  mx : ∀ y, F.E x y → Mx F y → S y
  few : Final F x → ∃ l : List F.W, l.length ≤ k ∧ ∀ y, S y → Mx F y ∨ y ∈ l
  full : ¬ Final F x → ∀ y, F.E x y → S y

theorem final_congr {x y : F.W} (h : F.E x y) (hx : Final F x) : Final F y :=
  fun a b ha hb => F.etrans (hx a b (F.etrans ha (F.esymm h)) hb) h

theorem Wd.congr {k : Nat} {x y : F.W} {S : F.W → Prop} (h : F.E x y) (w : Wd F k x S) : Wd F k y S where
  sub z hz := F.etrans (F.esymm h) (w.sub z hz)
  mx z hz := w.mx z (F.etrans h hz)
  few hy := w.few (final_congr (F.esymm h) hy)
  full hy z hz := w.full (fun hx => hy (final_congr h hx)) z (F.etrans h hz)

/-- The points of the new frame: the points of the worlds `S`. -/
structure Pnt (F : Frame) (k : Nat) where
  x : F.W
  S : F.W → Prop
  wd : Wd F k x S
  mem : S x

theorem Pnt.ext {k : Nat} : ∀ {p q : Pnt F k}, p.x = q.x → p.S = q.S → p = q
  | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, rfl, rfl => rfl

/-- Every world above contains a point above. -/
theorem Wd.above {k : Nat} {u z : F.W} {S : F.W → Prop} (w : Wd F k z S) (h : F.E u z) :
    ∃ v, F.R u v ∧ S v := by
  by_cases hz : Final F z
  · obtain ⟨m, hm, hmax⟩ := exists_max u
    exact ⟨m, hm, w.mx m (F.esymm (hz u m h hm)) hmax⟩
  · exact ⟨u, F.refl u, w.full hz u (F.esymm h)⟩

/-- The new frame. -/
def nw (F : Frame) (k : Nat) : QFrame where
  W := Pnt F k
  R p q := F.R p.x q.x
  E p q := p.S = q.S
  refl p := F.refl p.x
  trans h1 h2 := F.trans h1 h2
  erefl _ := rfl
  esymm h := h.symm
  etrans h1 h2 := h1.trans h2
  comm {p q r} h1 h2 := by
    have he : F.E p.x q.x := p.wd.sub _ (h1 ▸ q.mem)
    obtain ⟨u, hu, huz⟩ := F.comm he h2
    obtain ⟨v, hv, hS⟩ := r.wd.above huz
    exact ⟨⟨v, r.S, r.wd.congr (r.wd.sub v hS), hS⟩, F.trans hu hv, rfl⟩

/-- A world with a given point. -/
theorem wd_self {k : Nat} (hk : 1 ≤ k) (x : F.W) :
    Wd F k x fun y => F.E x y ∧ (Final F x → Mx F y ∨ y = x) where
  sub _ h := h.1
  mx _ h hm := ⟨h, fun _ => .inl hm⟩
  few hx := ⟨[x], hk, fun _ hy => (hy.2 hx).imp id fun h => List.mem_singleton.2 h⟩
  full hx _ hy := ⟨hy, fun h => absurd h hx⟩

/-- A copy of a given point. -/
def cp {k : Nat} (hk : 1 ≤ k) (x : F.W) : Pnt F k :=
  ⟨x, _, wd_self hk x, F.erefl x, fun _ => .inr rfl⟩

/-- The new frame does not change the truth of translated formulas. The valuations need not
agree. It is enough that they agree on the formulas `□p`. -/
theorem sat_nw {k : Nat} (hk : 1 ≤ k) {V : Nat → F.W → Prop} {U : Nat → Pnt F k → Prop}
    (hV : ∀ i x, (∀ y, F.R x y → V i y) ↔ ∀ q : Pnt F k, F.R x q.x → U i q) : ∀ (a : IFml) (p : Pnt F k),
    QSat (nw F k) U (T a) p ↔ Sat F V (T a) p.x
  | .atom i, p => (hV i p.x).symm
  | .bot, _ => Iff.rfl
  | .and a b, p => and_congr (sat_nw hk hV a p) (sat_nw hk hV b p)
  | .or a b, p => or_congr (sat_nw hk hV a p) (sat_nw hk hV b p)
  | .imp a b, p =>
      ⟨fun h y hy ha => (sat_nw hk hV b (cp hk y)).1 (h (cp hk y) hy ((sat_nw hk hV a (cp hk y)).2 ha)),
        fun h q hq ha => (sat_nw hk hV b q).2 (h _ hq ((sat_nw hk hV a q).1 ha))⟩
  | .all a, p => by
      constructor
      · intro h y hy z hz
        obtain ⟨v, hv, hS⟩ := (wd_self hk z).above hz
        exact (sat_nw hk hV a (cp hk z)).1
          (h ⟨v, _, (wd_self hk z).congr ((wd_self hk z).sub v hS), hS⟩ (F.trans hy hv) (cp hk z) rfl)
      · intro h q hq r hr
        have hr : q.S = r.S := hr
        exact (sat_nw hk hV a r).2 (h _ hq _ (q.wd.sub _ (hr ▸ r.mem)))
  | .ex a, p => by
      refine qsat_ex.trans (Iff.trans ?_ sat_ex.symm)
      constructor
      · rintro ⟨q, hq, ha⟩
        have hq : p.S = q.S := hq
        exact ⟨q.x, p.wd.sub _ (hq ▸ q.mem), (sat_nw hk hV a q).1 ha⟩
      · rintro ⟨y, hy, ha⟩
        obtain ⟨v, hv, hS⟩ := p.wd.above (F.esymm hy)
        exact ⟨⟨v, p.S, p.wd.congr (p.wd.sub v hS), hS⟩, rfl, (sat_nw hk hV a _).2 (persist a hv ha)⟩

end

/-- The logic of the new frames for the number `k`. -/
def Lk (k : Nat) (a : Fml) : Prop := ∀ G, (∃ F, G = nw F k) → QValid G a

/-- All these logics are modal companions of `MIPC`. -/
theorem lk_companion {k : Nat} (hk : 1 ≤ k) : Companion (Lk k) where
  logic := logic_of_frames _
  iff a := by
    constructor
    · intro h F V x
      refine (sat_nw hk (U := fun i q => V i q.x) (fun i x => ?_) a (cp hk x)).1 (h _ ⟨F, rfl⟩ _ _)
      exact ⟨fun h q hq => h _ hq, fun h y hy => h (cp hk y) hy⟩
    · rintro h _ ⟨F, rfl⟩ U p
      refine (sat_nw hk (V := fun i x => ∀ q : Pnt F k, F.R x q.x → U i q) (fun i x => ?_) a p).2 (h F _ _)
      exact ⟨fun h q hq => h _ hq q (F.refl _), fun h y hy q hq => h q (F.trans hy hq)⟩

/-! ## Finite conjunctions -/

def conj : Nat → (Nat → Fml) → Fml
  | 0, _ => .imp .bot .bot
  | n + 1, f => .and (conj n f) (f n)

def iconj : Nat → (Nat → IFml) → IFml
  | 0, _ => .imp .bot .bot
  | n + 1, f => .and (iconj n f) (f n)

theorem qsat_conj {G : QFrame} {V : Nat → G.W → Prop} {f : Nat → Fml} {x : G.W} :
    ∀ {n : Nat}, QSat G V (conj n f) x ↔ ∀ i, i < n → QSat G V (f i) x
  | 0 => ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ h => h⟩
  | n + 1 => by
      refine (and_congr (qsat_conj (n := n)) Iff.rfl).trans ⟨fun h i hi => ?_, fun h => ⟨fun i hi => h i (by omega), h n (by omega)⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact h.1 i hi
      · exact h.2

theorem qsat_iconj {G : QFrame} {V : Nat → G.W → Prop} {f : Nat → IFml} {x : G.W} :
    ∀ {n : Nat}, QSat G V (T (iconj n f)) x ↔ ∀ i, i < n → QSat G V (T (f i)) x
  | 0 => ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => h⟩
  | n + 1 => by
      refine (and_congr (qsat_iconj (n := n)) Iff.rfl).trans ⟨fun h i hi => ?_, fun h => ⟨fun i hi => h i (by omega), h n (by omega)⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact h.1 i hi
      · exact h.2

theorem sat_iconj {F : Frame} {V : Nat → F.W → Prop} {f : Nat → IFml} {x : F.W} :
    ∀ {n : Nat}, (∀ i, i < n → Sat F V (T (f i)) x) → Sat F V (T (iconj n f)) x
  | 0, _ => fun _ _ h => h
  | n + 1, h => ⟨sat_iconj fun i hi => h i (by omega), h n (by omega)⟩

/-! ## The separating formulas -/

/-- The world has points of the types `u 0, …, u (n-1)`. These types exclude each other, and
the points do not satisfy `t`, but they see a point where `□t` is true. -/
def A (n : Nat) (u : Nat → Fml) (t : Fml) : Fml :=
  .and (conj n fun i => .ex (.and (u i) (.and (.neg t) (.dia (.box t)))))
    (.all (conj n fun i => conj i fun j => .neg (.and (u i) (u j))))

/-- The formula `¬□◇A`. -/
def N (n : Nat) (u : Nat → Fml) (t : Fml) : Fml := .neg (.box (.dia (A n u t)))

/-- The conjunction of `∀(pᵢ₊₁ → pᵢ)` and `¬∀(pᵢ → pᵢ₊₁)` for `i < n`, and `∀¬¬pₙ`. So there are `n`
types of points, one for each `i < n`: the points where `pᵢ` is true, but not `pᵢ₊₁`. All these
types occur again and again. -/
def chi (n : Nat) : IFml :=
  .and (iconj n fun i => .and (.all (.imp (.atom (i + 1)) (.atom i)))
      (.imp (.all (.imp (.atom i) (.atom (i + 1)))) .bot))
    (.all (.imp (.imp (.atom n) .bot) .bot))

/-- The types that belong to `chi`. -/
def ty (i : Nat) : Fml := .and (.box (.atom i)) (.neg (.box (.atom (i + 1))))

/-- The formula `T χ → □◇A`. -/
def Ex (n : Nat) : Fml := .imp (T (chi n)) (.box (.dia (A n ty (.box (.atom n)))))

section
variable {F : Frame}

theorem Mx.up {m : F.W} (h : Mx F m) {k : Nat} {p q : Pnt F k} (hp : p.x = m) (hq : F.R p.x q.x) : q.x = m :=
  h _ (hp ▸ hq)

/-- Every point sees a maximal point of a final world. -/
theorem exists_final_max (x : F.W) : ∃ m, F.R x m ∧ Final F m ∧ Mx F m := by
  obtain ⟨z, hz, hf⟩ := exists_final x
  obtain ⟨m, hm, hmax⟩ := exists_max z
  exact ⟨m, F.trans hz hm, final_congr (F.esymm (hf z m (F.erefl z) hm)) hf, hmax⟩

/-- In a final world there are at most `k` types that are not maximal. -/
theorem valid_N {j k : Nat} (hj : 1 ≤ j) (hjk : j ≤ k) (u : Nat → Fml) (t : Fml) : Lk j (N (k + 1) u t) := by
  rintro _ ⟨F, rfl⟩ V p h
  obtain ⟨m, hm, hf, hmax⟩ := exists_final_max p.x
  obtain ⟨q, hq, hA⟩ := qsat_dia.1 (h (cp hj m) hm)
  have hqm : q.x = m := hmax _ hq
  obtain ⟨hA, hdis⟩ := hA
  obtain ⟨l, hl, hS⟩ := q.wd.few (hqm ▸ hf)
  have hA : ∀ i, i < k + 1 → ∃ z : Pnt F j, q.S = z.S ∧ QSat (nw F j) V (u i) z ∧ z.x ∈ l := by
    intro i hi
    obtain ⟨z, hz, h1, h2, h3⟩ := qsat_ex.1 (qsat_conj.1 hA i hi)
    have hz : q.S = z.S := hz
    refine ⟨z, hz, h1, (hS z.x (hz ▸ z.mem)).resolve_left fun hzm => h2 ?_⟩
    obtain ⟨r, hr, ht⟩ := qsat_dia.1 h3
    have hr : r.x = z.x := hzm _ hr
    exact ht z (show F.R r.x z.x from hr ▸ F.refl _)
  let z : Nat → F.W := fun i => if hi : i < k + 1 then (hA i hi).choose.x else m
  have hz : ∀ i (hi : i < k + 1), z i = (hA i hi).choose.x := fun i hi => by simp only [z, dite_eq_left hi]
  have ne : ∀ i i', i' < i → i < k + 1 → z i ≠ z i' := by
    intro i i' hii hi e
    have hi' : i' < k + 1 := by omega
    rw [hz i hi, hz i' hi'] at e
    have h1 := (hA i hi).choose_spec
    have h2 := (hA i' hi').choose_spec
    have : (hA i hi).choose = (hA i' hi').choose := Pnt.ext e (h1.1.symm.trans h2.1)
    exact qsat_conj.1 (qsat_conj.1 (hdis _ h1.1) i hi) i' hii ⟨h1.2.1, this ▸ h2.2.1⟩
  obtain ⟨y, hy, hyl⟩ := QGrzCompanion.Rw.exists_not_mem ((List.range (k + 1)).map z) l
    (List.pairwise_map.2 (List.Pairwise.imp_of_mem (fun {a b} _ hb hab e =>
      ne b a hab (List.mem_range.1 hb) e.symm) List.pairwise_lt_range)) (by simp; omega)
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
  have hi := List.mem_range.1 hi
  exact hyl (hz i hi ▸ (hA i hi).choose_spec.2.2)

/-- If `T (chi n)` is true, then we see worlds with `n` types that are not maximal. -/
theorem valid_Ex {k n : Nat} (hk : 1 ≤ k) (hn : n ≤ k) : Lk k (Ex n) := by
  rintro _ ⟨F, rfl⟩ V p' h p hpp
  have h : QSat (nw F k) V (T (chi n)) p := qpersist _ hpp h
  obtain ⟨m, hm, hf, hmax⟩ := exists_final_max p.x
  -- The truth of `□p` at a point of the new frame depends on the old point only.
  let B : Nat → F.W → Prop := fun i x => ∀ q : Pnt F k, F.R x q.x → V i q
  have Bup : ∀ {i x y}, F.R x y → B i x → B i y := fun hxy h q hq => h q (F.trans hxy hq)
  obtain ⟨h1, h2⟩ := h
  have h1 := qsat_iconj.1 h1
  -- Every point of the final world has a copy in some world that `p` sees.
  have see : ∀ x, F.E x m → ∃ q : Pnt F k, F.R p.x q.x ∧ q.S = (cp hk x : Pnt F k).S := fun x hx =>
    ⟨⟨m, _, (wd_self hk x).congr hx, hx, fun _ => .inl hmax⟩, hm, rfl⟩
  have chain : ∀ i, i < n → ∀ x, F.E x m → B (i + 1) x → B i x := by
    intro i hi x hx hB
    obtain ⟨q, hq, hS⟩ := see x hx
    exact (h1 i hi).1 q hq (cp hk x) hS (cp hk x) (F.refl x) hB
  have chain' : ∀ d i, i + d ≤ n → ∀ x, F.E x m → B (i + d) x → B i x := by
    intro d
    induction d with
    | zero => exact fun _ _ _ _ h => h
    | succ d ih => exact fun i hi x hx h => ih i (by omega) x hx (chain (i + d) (by omega) x hx h)
  have top : ∀ x, F.E x m → ∃ y, F.R x y ∧ B n y := by
    intro x hx
    obtain ⟨q, hq, hS⟩ := see x hx
    refine Classical.byContradiction fun hc => h2 q hq (cp hk x) hS (cp hk x) (F.refl x) fun r hr hB => ?_
    exact hc ⟨r.x, hr, hB⟩
  have occ : ∀ i, i < n → ∃ x, F.E x m ∧ B i x ∧ ¬ B (i + 1) x := by
    intro i hi
    refine Classical.byContradiction fun hc => (h1 i hi).2 (cp hk m) hm fun q hq r hr s hs hB => ?_
    have hq : q.x = m := hmax _ hq
    have hr : q.S = r.S := hr
    have hrm : F.E r.x m := F.esymm (hq ▸ q.wd.sub _ (hr ▸ r.mem))
    exact Classical.byContradiction fun hB' => hc ⟨s.x, hf _ _ hrm hs, hB, hB'⟩
  let x : Nat → F.W := fun i => if hi : i < n then (occ i hi).choose else m
  have hx : ∀ i, i < n → F.E (x i) m ∧ B i (x i) ∧ ¬ B (i + 1) (x i) := fun i hi => by
    simp only [x, dite_eq_left hi]; exact (occ i hi).choose_spec
  -- The world that consists of these points and the maximal ones.
  let S : F.W → Prop := fun y => F.E m y ∧ (Mx F y ∨ y ∈ (List.range n).map x)
  have wd : Wd F k m S :=
    ⟨fun _ h => h.1, fun _ h hm => ⟨h, .inl hm⟩,
      fun _ => ⟨(List.range n).map x, by simpa using hn, fun _ h => h.2⟩, fun h => absurd hf h⟩
  let q0 : Pnt F k := ⟨m, S, wd, F.erefl m, .inl hmax⟩
  have mem : ∀ i, i < n → S (x i) := fun i hi =>
    ⟨F.esymm (hx i hi).1, .inr (List.mem_map_of_mem (List.mem_range.2 hi))⟩
  refine qsat_dia.2 ⟨q0, hm, qsat_conj.2 fun i hi => ?_, fun z hz => qsat_conj.2 fun i hi => qsat_conj.2 fun j hj => ?_⟩
  · refine qsat_ex.2 ⟨⟨x i, S, wd.congr (F.esymm (hx i hi).1), mem i hi⟩, rfl, ⟨(hx i hi).2.1, (hx i hi).2.2⟩, ?_, ?_⟩
    · intro hB
      have e : i + 1 + (n - (i + 1)) = n := by omega
      exact (hx i hi).2.2 (chain' (n - (i + 1)) (i + 1) (by omega) _ (hx i hi).1 (e.symm ▸ hB))
    · obtain ⟨y, hy, hB⟩ := top _ (hx i hi).1
      exact qsat_dia.2 ⟨cp hk y, hy, fun r hr => Bup hr hB⟩
  · rintro ⟨h1, h2⟩
    have hz : S = z.S := hz
    have hzm : F.E z.x m := F.esymm (hz ▸ z.mem : S z.x).1
    have e : j + 1 + (i - (j + 1)) = i := by omega
    exact h2.2 (chain' (i - (j + 1)) (j + 1) (by omega) _ hzm (e.symm ▸ h1.1))

end

/-- One world with the points `0 < 1 < … < n`. -/
def line (n : Nat) : Frame where
  W := Fin (n + 1)
  R x y := x.val ≤ y.val
  E _ _ := True
  refl _ := Nat.le_refl _
  trans h1 h2 := Nat.le_trans h1 h2
  antisymm h1 h2 := Fin.ext (Nat.le_antisymm h1 h2)
  erefl _ := trivial
  esymm _ := trivial
  etrans _ _ := trivial
  comm {x _ _} _ _ := ⟨x, Nat.le_refl _, trivial⟩
  points := List.finRange (n + 1)
  mem_points := List.mem_finRange

/-- `MIPC` does not prove `¬ chi n`. -/
theorem not_L0_chi (n : Nat) : ¬ L0 (T (.imp (chi n) .bot)) := by
  intro h
  let V : Nat → (line n).W → Prop := fun i x => i ≤ Fin.val x
  have B : ∀ i (x : (line n).W), Sat (line n) V (.box (.atom i)) x ↔ i ≤ Fin.val x := fun i x =>
    ⟨fun h => h x (Nat.le_refl _), fun h y hy => Nat.le_trans h hy⟩
  let top : (line n).W := Fin.last n
  refine h (line n) V top top (Nat.le_refl _) ⟨sat_iconj fun i hi => ⟨?_, ?_⟩, ?_⟩
  · intro _ _ _ _ z _ h
    exact (B i z).2 (Nat.le_of_succ_le ((B (i + 1) z).1 h))
  · intro y _ h
    let z : (line n).W := ⟨i, by omega⟩
    have := (B (i + 1) z).1 (h y (Nat.le_refl _) z trivial z (Nat.le_refl _) ((B i z).2 (Nat.le_refl _)))
    exact Nat.not_succ_le_self i this
  · intro _ _ z _ z' _ h
    refine h top ?_ ((B n top).2 (Nat.le_refl _))
    exact Nat.le_of_lt_succ (Fin.isLt z')

/-- **No companion contains two of these logics.** -/
theorem incompatible {k j : Nat} (hk : 1 ≤ k) (hkj : k < j) {M : Fml → Prop} (hM : Companion M)
    (h1 : ∀ a, Lk k a → M a) (h2 : ∀ a, Lk j a → M a) : False := by
  have L := hM.logic
  have a := h1 _ (valid_N hk (Nat.le_refl k) ty (.box (.atom (k + 1))))
  have b := h2 _ (valid_Ex (k := j) (n := k + 1) (by omega) hkj)
  -- From `a → b` and `¬ b` we get `¬ a`.
  have c : M (.imp (T (chi (k + 1))) .bot) := L.mp (L.mp (L.s _ _ _) (L.mp (L.k _ _) a)) b
  exact not_L0_chi (k + 1) ((hM.iff (.imp (chi (k + 1)) .bot)).1 (L.box c))

/-! ## Maximal companions -/

/-- A list of formulas. The first number bounds the depth. -/
def dec : Nat → Nat → Fml
  | 0, _ => .bot
  | f + 1, n => match (unp n).1, (unp n).2 with
    | 0, m => .atom m
    | 1, m => .and (dec f (unp m).1) (dec f (unp m).2)
    | 2, m => .or (dec f (unp m).1) (dec f (unp m).2)
    | 3, m => .imp (dec f (unp m).1) (dec f (unp m).2)
    | 4, m => .box (dec f m)
    | 5, m => .all (dec f m)
    | _, _ => .bot

theorem dec_surj : ∀ a : Fml, ∃ f n, ∀ f', f ≤ f' → dec f' n = a := by
  have two : ∀ (c : Nat) (op : Fml → Fml → Fml),
      (∀ f n m, unp n = (c, m) → dec (f + 1) n = op (dec f (unp m).1) (dec f (unp m).2)) →
      ∀ a b, (∃ f n, ∀ f', f ≤ f' → dec f' n = a) → (∃ f n, ∀ f', f ≤ f' → dec f' n = b) →
      ∃ f n, ∀ f', f ≤ f' → dec f' n = op a b := by
    rintro c op h a b ⟨f1, n1, h1⟩ ⟨f2, n2, h2⟩
    obtain ⟨m, hm⟩ := unp_surj n1 n2
    obtain ⟨n, hn⟩ := unp_surj c m
    refine ⟨f1 + f2 + 1, n, fun f' hf' => ?_⟩
    obtain ⟨g, rfl⟩ : ∃ g, f' = g + 1 := ⟨f' - 1, by omega⟩
    rw [h g n m hn, hm, h1 g (by omega), h2 g (by omega)]
  have one : ∀ (c : Nat) (op : Fml → Fml),
      (∀ f n m, unp n = (c, m) → dec (f + 1) n = op (dec f m)) →
      ∀ a, (∃ f n, ∀ f', f ≤ f' → dec f' n = a) → ∃ f n, ∀ f', f ≤ f' → dec f' n = op a := by
    rintro c op h a ⟨f1, n1, h1⟩
    obtain ⟨n, hn⟩ := unp_surj c n1
    refine ⟨f1 + 1, n, fun f' hf' => ?_⟩
    obtain ⟨g, rfl⟩ : ∃ g, f' = g + 1 := ⟨f' - 1, by omega⟩
    rw [h g n n1 hn, h1 g (by omega)]
  intro a
  induction a with
  | atom p =>
    obtain ⟨n, hn⟩ := unp_surj 0 p
    refine ⟨1, n, fun f' hf' => ?_⟩
    obtain ⟨g, rfl⟩ : ∃ g, f' = g + 1 := ⟨f' - 1, by omega⟩
    simp only [dec, hn]
  | bot =>
    obtain ⟨n, hn⟩ := unp_surj 6 0
    refine ⟨1, n, fun f' hf' => ?_⟩
    obtain ⟨g, rfl⟩ : ∃ g, f' = g + 1 := ⟨f' - 1, by omega⟩
    simp only [dec, hn]
  | and a b iha ihb => exact two 1 .and (fun f n m h => by simp only [dec, h]) a b iha ihb
  | or a b iha ihb => exact two 2 .or (fun f n m h => by simp only [dec, h]) a b iha ihb
  | imp a b iha ihb => exact two 3 .imp (fun f n m h => by simp only [dec, h]) a b iha ihb
  | box a ih => exact one 4 .box (fun f n m h => by simp only [dec, h]) a ih
  | all a ih => exact one 5 .all (fun f n m h => by simp only [dec, h]) a ih

/-- There is a list of all formulas. -/
theorem exists_enum : ∃ e : Nat → Fml, ∀ a, ∃ n, e n = a := by
  refine ⟨fun n => dec (unp n).1 (unp n).2, fun a => ?_⟩
  obtain ⟨f, m, h⟩ := dec_surj a
  obtain ⟨n, hn⟩ := unp_surj f m
  exact ⟨n, by simp only [hn]; exact h f (Nat.le_refl f)⟩

/-- The union of a chain of companions is a companion. -/
theorem union_companion {M : Nat → Fml → Prop} (h : ∀ n, Companion (M n))
    (hM : ∀ n a, M n a → M (n + 1) a) : Companion fun a => ∃ n, M n a := by
  have mono : ∀ {i j}, i ≤ j → ∀ a, M i a → M j a := fun h => by
    induction h with
    | refl => exact fun _ h => h
    | step _ ih => exact fun a h => hM _ a (ih a h)
  have L := (h 0).logic
  refine ⟨?_, fun a => ⟨fun ⟨n, hn⟩ => ((h n).iff a).1 hn, fun ha => ⟨0, ((h 0).iff a).2 ha⟩⟩⟩
  exact {
    k := fun a b => ⟨0, L.k a b⟩
    s := fun a b c => ⟨0, L.s a b c⟩
    andI := fun a b => ⟨0, L.andI a b⟩
    andL := fun a b => ⟨0, L.andL a b⟩
    andR := fun a b => ⟨0, L.andR a b⟩
    orL := fun a b => ⟨0, L.orL a b⟩
    orR := fun a b => ⟨0, L.orR a b⟩
    orE := fun a b c => ⟨0, L.orE a b c⟩
    dne := fun a => ⟨0, L.dne a⟩
    boxK := fun a b => ⟨0, L.boxK a b⟩
    boxT := fun a => ⟨0, L.boxT a⟩
    box4 := fun a => ⟨0, L.box4 a⟩
    allK := fun a b => ⟨0, L.allK a b⟩
    allT := fun a => ⟨0, L.allT a⟩
    all5 := fun a => ⟨0, L.all5 a⟩
    comm := fun a => ⟨0, L.comm a⟩
    mp := fun ⟨i, hi⟩ ⟨j, hj⟩ => ⟨i + j, (h (i + j)).logic.mp (mono (Nat.le_add_right i j) _ hi) (mono (Nat.le_add_left j i) _ hj)⟩
    box := fun ⟨i, hi⟩ => ⟨i, (h i).logic.box hi⟩
    all := fun ⟨i, hi⟩ => ⟨i, (h i).logic.all hi⟩
    subst := fun f ⟨i, hi⟩ => ⟨i, (h i).logic.subst f hi⟩ }

/-- Every modal companion is contained in a maximal one. -/
theorem exists_maximal {M : Fml → Prop} (hM : Companion M) : ∃ N, Maximal N ∧ ∀ a, M a → N a := by
  classical
  obtain ⟨e, he⟩ := exists_enum
  -- In step `n` we choose a companion that contains the formula `e n`, if there is one.
  have step : ∀ (n : Nat) (P : {P // Companion P}), ∃ Q : {Q // Companion Q}, (∀ a, P.1 a → Q.1 a) ∧
      ((∃ R, Companion R ∧ (∀ a, P.1 a → R a) ∧ R (e n)) → Q.1 (e n)) := by
    intro n P
    by_cases h : ∃ R, Companion R ∧ (∀ a, P.1 a → R a) ∧ R (e n)
    · obtain ⟨R, h1, h2, h3⟩ := h
      exact ⟨⟨R, h1⟩, h2, fun _ => h3⟩
    · exact ⟨P, fun _ h => h, fun h' => absurd h' h⟩
  let c : Nat → {P // Companion P} := fun n => Nat.rec ⟨M, hM⟩ (fun n P => (step n P).choose) n
  have hc : ∀ n, (∀ a, (c n).1 a → (c (n + 1)).1 a) ∧
      ((∃ R, Companion R ∧ (∀ a, (c n).1 a → R a) ∧ R (e n)) → (c (n + 1)).1 (e n)) :=
    fun n => (step n (c n)).choose_spec
  refine ⟨fun a => ∃ n, (c n).1 a, ⟨union_companion (fun n => (c n).2) fun n => (hc n).1, ?_⟩, fun a h => ⟨0, h⟩⟩
  intro N hN hsub a ha
  obtain ⟨n, rfl⟩ := he a
  exact ⟨n + 1, (hc n).2 ⟨N, hN, fun b hb => hsub b ⟨n, hb⟩, ha⟩⟩

/-- **Theorem 9.** There are infinitely many maximal modal companions of `MIPC`: a sequence of
maximal companions without repetitions. -/
theorem theorem9 : ∃ M : Nat → Fml → Prop, (∀ n, Maximal (M n)) ∧ ∀ i j, i ≠ j → M i ≠ M j := by
  have h : ∀ n, ∃ N, Maximal N ∧ ∀ a, Lk (n + 1) a → N a := fun n =>
    exists_maximal (lk_companion (Nat.le_add_left 1 n))
  have key : ∀ i j, i < j → (h i).choose ≠ (h j).choose := fun i j hij e =>
    incompatible (Nat.le_add_left 1 i) (Nat.succ_lt_succ hij) (h i).choose_spec.1.companion
      (h i).choose_spec.2 fun a ha => e ▸ (h j).choose_spec.2 a ha
  refine ⟨fun n => (h n).choose, fun n => (h n).choose_spec.1, fun i j hij => ?_⟩
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · exact fun e => key j i h e.symm

end Monadic
