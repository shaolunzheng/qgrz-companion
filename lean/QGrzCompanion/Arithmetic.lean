import QGrzCompanion.Chain
import QGrzCompanion.TreeFormula

/-!
# `QInt` has no greatest modal companion

We consider modal logics that contain `QS4` and are closed under the rules and under
substitution (`PLogic`). Let `FL` be the logic of the frame of the canonical model: a formula
belongs to it if it is true at all worlds for all interpretations of the predicate letters.
`FL` is a modal companion of `QInt`.

There is an intuitionistic sentence `arith` and a modal formula `Std` with the following
property. If the translation of `arith` is true at a world of this frame, and if the
translation of a further sentence `start` is not, then the individuals with the property `Std`
are exactly the numerals `0, 1, 2, …`, and two predicate letters are addition and
multiplication (`std_iff`, `tr_iff`). This holds for all interpretations of the letters.

So for every sentence `s` of arithmetic there is a modal formula `enc s` such that `FL`
contains `enc s` if `s` is true. No modal companion of `QInt` contains both `enc s` and
`enc (¬s)` (`enc_incompatible`). If there were a greatest modal companion, then a sentence `s`
would be true if and only if `QS4` with the axiom `enc s` is a modal companion of `QInt`
(`true_iff_companion`). The second condition can be expressed in arithmetic, and this
contradicts Tarski's theorem on the undefinability of truth. The last step is not formalized.
-/

namespace QGrzCompanion

/-! ## Logics that are closed under substitution -/

/-- Substitution of formulas for predicate letters. In the formula `f p n`, which replaces the
letter `p` with `n` places, the first `n` variables stand for these places, and the other ones
are parameters. The number `k` counts the quantifiers that we have passed. -/
def MFml.psub (f : Nat → Nat → MFml) : Nat → MFml → MFml
  | k, atom p xs => (f p xs.length).ren fun i => (xs[i]?).getD (i - xs.length + k)
  | _, bot => bot
  | k, and a b => and (a.psub f k) (b.psub f k)
  | k, or a b => or (a.psub f k) (b.psub f k)
  | k, imp a b => imp (a.psub f k) (b.psub f k)
  | k, all a => all (a.psub f (k + 1))
  | k, ex a => ex (a.psub f (k + 1))
  | k, box a => box (a.psub f k)

/-- A modal predicate logic: it contains `QS4`, and it is closed under the rules and under
substitution. -/
structure PLogic (M : MFml → Prop) : Prop where
  qs4 : ∀ {a}, QS4 a → M a
  mp : ∀ {a b}, M (.imp a b) → M a → M b
  gen : ∀ {a}, M a → M (.all a)
  nec : ∀ {a}, M a → M (.box a)
  sub : ∀ {a} (f : Nat → Nat → MFml), M a → M (a.psub f 0)

/-- The smallest logic that contains the formula `x`, given by a calculus. -/
inductive Gen (x : MFml) : MFml → Prop
  | ax : Gen x x
  | qs4 {a} : QS4 a → Gen x a
  | mp {a b} : Gen x (.imp a b) → Gen x a → Gen x b
  | gen {a} : Gen x a → Gen x (.all a)
  | nec {a} : Gen x a → Gen x (.box a)
  | sub {a} (f : Nat → Nat → MFml) : Gen x a → Gen x (a.psub f 0)

theorem gen_logic (x : MFml) : PLogic (Gen x) := ⟨.qs4, .mp, .gen, .nec, .sub⟩

theorem Gen.least {x : MFml} {M : MFml → Prop} (hM : PLogic M) (hx : M x) {a : MFml} (h : Gen x a) : M a := by
  induction h with
  | ax => exact hx
  | qs4 h => exact hM.qs4 h
  | mp _ _ ih1 ih2 => exact hM.mp ih1 ih2
  | gen _ ih => exact hM.gen ih
  | nec _ ih => exact hM.nec ih
  | sub f _ ih => exact hM.sub f ih

/-- A logic between `QS4` and a modal companion of `QInt` is a modal companion. -/
theorem companion_between {M N : MFml → Prop} (hM : PLogic M) (h : ∀ a, M a → N a)
    (hN : IsModalCompanion N QInt) : IsModalCompanion M QInt := fun a =>
  ⟨fun ha => hM.qs4 (qs4_of_qint ha), fun ha => (hN a).2 (h _ ha)⟩

/-! ## The frame of the canonical model -/

namespace World

/-- An interpretation of the predicate letters: which atoms are true at which world. -/
abbrev Itp := Nat → List U → World → Prop

/-- Truth at a world, for an arbitrary interpretation. -/
def MS (r : Itp) : MFml → World → (Nat → U) → Prop
  | .atom p xs, w, g => r p (xs.map g) w
  | .bot, _, _ => False
  | .and a b, w, g => MS r a w g ∧ MS r b w g
  | .or a b, w, g => MS r a w g ∨ MS r b w g
  | .imp a b, w, g => MS r a w g → MS r b w g
  | .all a, w, g => ∀ d, w.D d → MS r a w (cons d g)
  | .ex a, w, g => ∃ d, w.D d ∧ MS r a w (cons d g)
  | .box a, w, g => ∀ v, Le w v → MS r a v g

theorem ms_ren (r : Itp) : ∀ (a : MFml) (f : Nat → Nat) (w : World) (g : Nat → U),
    MS r (a.ren f) w g ↔ MS r a w fun n => g (f n)
  | .atom p xs, f, w, g => by simp only [MFml.ren, MS, List.map_map]; exact Iff.rfl
  | .bot, _, _, _ => Iff.rfl
  | .and a b, f, w, g => and_congr (ms_ren r a f w g) (ms_ren r b f w g)
  | .or a b, f, w, g => or_congr (ms_ren r a f w g) (ms_ren r b f w g)
  | .imp a b, f, w, g => imp_congr (ms_ren r a f w g) (ms_ren r b f w g)
  | .all a, f, w, g => by
      refine forall_congr' fun d => imp_congr Iff.rfl ?_
      have := ms_ren r a (up f) w (cons d g)
      rwa [cons_up] at this
  | .ex a, f, w, g => by
      refine exists_congr fun d => and_congr Iff.rfl ?_
      have := ms_ren r a (up f) w (cons d g)
      rwa [cons_up] at this
  | .box a, f, w, g => forall_congr' fun v => imp_congr Iff.rfl (ms_ren r a f v g)

/-- The assignment that starts with the elements of a list. -/
def app (l : List U) (h : Nat → U) (i : Nat) : U := (l[i]?).getD (h (i - l.length))

/-- Substitution corresponds to a change of the interpretation. -/
theorem ms_psub (r : Itp) (f : Nat → Nat → MFml) (h : Nat → U) : ∀ (a : MFml) (k : Nat) (w : World)
    (g : Nat → U), (∀ j, g (j + k) = h j) →
    (MS r (a.psub f k) w g ↔ MS (fun p l v => MS r (f p l.length) v (app l h)) a w g)
  | .atom p xs, k, w, g, hg => by
      refine (ms_ren r _ _ w g).trans ?_
      show _ ↔ MS r (f p (xs.map g).length) w (app (xs.map g) h)
      have : (fun n => g ((xs[n]?).getD (n - xs.length + k))) = app (xs.map g) h := by
        funext n
        simp only [app, List.getElem?_map, List.length_map]
        cases xs[n]? with
        | none => exact hg _
        | some x => rfl
      rw [this, List.length_map]
  | .bot, _, _, _, _ => Iff.rfl
  | .and a b, k, w, g, hg => and_congr (ms_psub r f h a k w g hg) (ms_psub r f h b k w g hg)
  | .or a b, k, w, g, hg => or_congr (ms_psub r f h a k w g hg) (ms_psub r f h b k w g hg)
  | .imp a b, k, w, g, hg => imp_congr (ms_psub r f h a k w g hg) (ms_psub r f h b k w g hg)
  | .all a, k, w, g, hg => forall_congr' fun d => imp_congr Iff.rfl
      (ms_psub r f h a (k + 1) w (cons d g) hg)
  | .ex a, k, w, g, hg => exists_congr fun d => and_congr Iff.rfl
      (ms_psub r f h a (k + 1) w (cons d g) hg)
  | .box a, k, w, g, hg => forall_congr' fun v => imp_congr Iff.rfl (ms_psub r f h a k v g hg)

/-- **Soundness.** -/
theorem ms_of_qs4 (r : Itp) {a : MFml} (h : QS4 a) : ∀ w g, Good w g → MS r a w g := by
  unfold QS4 at h
  induction h with
  | extra h => exact h.elim
  | k a b => exact fun _ _ _ ha _ => ha
  | s a b c => exact fun _ _ _ h1 h2 ha => h1 ha (h2 ha)
  | andI a b => exact fun _ _ _ ha hb => ⟨ha, hb⟩
  | andL a b => exact fun _ _ _ h => h.1
  | andR a b => exact fun _ _ _ h => h.2
  | orL a b => exact fun _ _ _ h => .inl h
  | orR a b => exact fun _ _ _ h => .inr h
  | orE a b c => exact fun _ _ _ h1 h2 h => h.elim h1 h2
  | dne a => exact fun _ _ _ h => Classical.not_not.1 h
  | allE a t => intro w g hg h; rw [ms_ren, cons_inst]; exact h _ (hg t)
  | allD a b => exact fun w g _ h hb d hd => h d hd ((ms_ren r b Nat.succ w _).2 hb)
  | exI a t => intro w g hg h; rw [ms_ren, cons_inst] at h; exact ⟨_, hg t, h⟩
  | exD a b => exact fun w g _ h ⟨d, hd, ha⟩ => (ms_ren r b Nat.succ w _).1 (h d hd ha)
  | boxK a b => exact fun _ _ _ h1 h2 v hv => h1 v hv (h2 v hv)
  | boxT a => exact fun w _ _ h => h w (Le.refl w)
  | box4 a => exact fun _ _ _ h v hv u hu => h u (hv.trans hu)
  | mp _ _ ih1 ih2 => exact fun w g hg => ih1 w g hg (ih2 w g hg)
  | gen _ ih => exact fun w g hg d hd => ih w _ (hg.cons hd)
  | nec _ ih => exact fun w g hg v hv => ih v g (hv.good hg)

/-- For the canonical interpretation this is truth in the canonical model. -/
theorem ms_sat : ∀ (a : MFml) (w : World) (g : Nat → U),
    MS (fun p l v => v.S (.atom p (List.range l.length)) (app l fun _ => v.enum 0)) a w g ↔ Sat a w g
  | .atom p xs, w, g => by
      show w.S (.atom p (List.range (xs.map g).length)) (app (xs.map g) _) ↔ w.S (.atom p xs) g
      have e : IFml.atom p xs = (IFml.atom p (List.range xs.length)).ren fun i => (xs[i]?).getD 0 := by
        simp only [IFml.ren]
        congr 1
        refine List.ext_getElem (by simp) fun i h1 h2 => ?_
        simp [h1]
      rw [e, w.ren, List.length_map]
      refine ⟨w.loc _ fun n hn => ?_, w.loc _ fun n hn => ?_⟩ <;>
      · have hn : n < xs.length := List.mem_range.1 hn
        simp [app, hn]
  | .bot, _, _ => Iff.rfl
  | .and a b, w, g => and_congr (ms_sat a w g) (ms_sat b w g)
  | .or a b, w, g => or_congr (ms_sat a w g) (ms_sat b w g)
  | .imp a b, w, g => imp_congr (ms_sat a w g) (ms_sat b w g)
  | .all a, w, g => forall_congr' fun d => imp_congr Iff.rfl (ms_sat a w _)
  | .ex a, w, g => exists_congr fun d => and_congr Iff.rfl (ms_sat a w _)
  | .box a, _, g => forall_congr' fun v => imp_congr Iff.rfl (ms_sat a v g)

end World

/-- The logic of the frame of the canonical model. -/
def FL (a : MFml) : Prop := ∀ (r : World.Itp) w g, World.Good w g → World.MS r a w g

theorem fl_logic : PLogic FL where
  qs4 h r := World.ms_of_qs4 r h
  mp h1 h2 r w g hg := h1 r w g hg (h2 r w g hg)
  gen h r w _ hg _ hd := h r w _ (hg.cons hd)
  nec h r _ g hg v hv := h r v g (hv.good hg)
  sub f h r w g hg := (World.ms_psub r f g _ 0 w g fun _ => rfl).2 (h _ w g hg)

/-- `FL` is a modal companion of `QInt`. -/
theorem fl_companion : IsModalCompanion FL QInt := fun a =>
  ⟨fun h => fl_logic.qs4 (qs4_of_qint h), fun h => World.complete fun w g hg =>
    (World.sat_T a w g hg).1 ((World.ms_sat _ w g).1 (h _ w g hg))⟩

namespace World

theorem ms_dia {r : Itp} {a : MFml} {w : World} {g : Nat → U} :
    MS r (.neg (.box (.neg a))) w g ↔ ∃ v, Le w v ∧ MS r a v g :=
  ⟨fun h => Classical.not_not.1 fun hn => h fun v hv ha => hn ⟨v, hv, ha⟩,
    fun ⟨v, hv, ha⟩ h => h v hv ha⟩

theorem ms_alls (r : Itp) : ∀ (n : Nat) (a : MFml) (w : World) (g : Nat → U),
    MS r (alls n a) w g ↔ ∀ l : List U, l.length = n → (∀ x, x ∈ l → w.D x) → MS r a w (consL l g)
  | 0, a, w, g => ⟨fun h l hl _ => by cases l with
      | nil => exact h
      | cons => simp at hl, fun h => h [] rfl fun _ h => nomatch h⟩
  | n + 1, a, w, g => by
      constructor
      · intro h l hl hD
        cases l with
        | nil => simp at hl
        | cons d l => exact (ms_alls r n a w _).1 (h d (hD d (.head _))) l (by simpa using hl) fun x hx => hD x (.tail _ hx)
      · intro h d hd
        refine (ms_alls r n a w _).2 fun l hl hD => h (d :: l) (by simp [hl]) fun x hx => ?_
        cases hx with
        | head => exact hd
        | tail _ hx => exact hD x hx

end World

/-- `FL` contains the logics `QLKurN n` and their union. -/
theorem qlkurAll_sub_fl {a : MFml} (h : QLKurAll a) : FL a := by
  unfold QLKurAll at h
  induction h with
  | extra h =>
    obtain ⟨n, a, rfl⟩ := h
    intro r w g _ h
    obtain ⟨s, hs, _, h1⟩ := (World.limits w).point (n := n) (K := fun l v => World.MS r (.box a) v (consL l g))
      (fun huv h u hu => h u (World.Le.trans huv hu))
      (fun v hv l hl hD => by
        obtain ⟨u, hu, h1⟩ := World.ms_dia.1 ((World.ms_alls r n _ v g).1 (h v hv) l hl hD)
        exact ⟨u, World.Le.trans hv hu, hu, h1⟩) w (World.Le.refl w)
    exact World.ms_dia.2 ⟨s, hs, (World.ms_alls r n a s g).2 fun l hl hD => h1 l hl hD s (World.Le.refl s)⟩
  | k a b => exact fl_logic.qs4 (.k a b)
  | s a b c => exact fl_logic.qs4 (.s a b c)
  | andI a b => exact fl_logic.qs4 (.andI a b)
  | andL a b => exact fl_logic.qs4 (.andL a b)
  | andR a b => exact fl_logic.qs4 (.andR a b)
  | orL a b => exact fl_logic.qs4 (.orL a b)
  | orR a b => exact fl_logic.qs4 (.orR a b)
  | orE a b c => exact fl_logic.qs4 (.orE a b c)
  | dne a => exact fl_logic.qs4 (.dne a)
  | allE a t => exact fl_logic.qs4 (.allE a t)
  | allD a b => exact fl_logic.qs4 (.allD a b)
  | exI a t => exact fl_logic.qs4 (.exI a t)
  | exD a b => exact fl_logic.qs4 (.exD a b)
  | boxK a b => exact fl_logic.qs4 (.boxK a b)
  | boxT a => exact fl_logic.qs4 (.boxT a)
  | box4 a => exact fl_logic.qs4 (.box4 a)
  | mp _ _ ih1 ih2 => exact fl_logic.mp ih1 ih2
  | gen _ ih => exact fl_logic.gen ih
  | nec _ ih => exact fl_logic.nec ih

/-! ## The intuitionistic sentences -/

namespace Ar

abbrev Z (x : Nat) : IFml := .atom 0 [x]
abbrev S (x y : Nat) : IFml := .atom 1 [x, y]
abbrev L (x y : Nat) : IFml := .atom 2 [x, y]
abbrev Ad (x y z : Nat) : IFml := .atom 3 [x, y, z]
abbrev Mu (x y z : Nat) : IFml := .atom 4 [x, y, z]
abbrev G (y i : Nat) : IFml := .atom 5 [y, i]
abbrev C (k : Nat) : IFml := .atom 6 [k]

/-- `a → b` -/
infixr:60 " ⇒ " => IFml.imp

def all2 (a : IFml) : IFml := .all (.all a)
def all3 (a : IFml) : IFml := .all (all2 a)
def all4 (a : IFml) : IFml := .all (all3 a)
def all5 (a : IFml) : IFml := .all (all4 a)

/-- Zero `Z`, successor `S`, and the order `L`. -/
def order : IFml :=
  .and (.ex (Z 0))
  (.and (.all (.ex (S 1 0)))
  (.and (.all (.or (Z 0) (.ex (S 0 1))))
  (.and (all2 (L 1 0 ⇒ Z 0 ⇒ .bot))
  (.and (all3 (Z 2 ⇒ S 1 0 ⇒ L 2 0))
  (.and (all4 (L 3 2 ⇒ S 3 1 ⇒ S 2 0 ⇒ L 1 0))
  (all4 (L 1 0 ⇒ S 3 1 ⇒ S 2 0 ⇒ L 3 2)))))))

/-- Addition `Ad` and multiplication `Mu`. -/
def ring : IFml :=
  .and (all3 (Z 2 ⇒ Z 1 ⇒ Z 0 ⇒ Ad 2 1 0))
  (.and (all5 (Ad 4 3 2 ⇒ S 4 1 ⇒ S 2 0 ⇒ Ad 1 3 0))
  (.and (all5 (Ad 4 3 2 ⇒ S 3 1 ⇒ S 2 0 ⇒ Ad 4 1 0))
  (.and (all4 (Ad 3 2 1 ⇒ Ad 3 2 0 ⇒ L 1 0 ⇒ .bot))
  (.and (all3 (Z 1 ⇒ Z 0 ⇒ Mu 2 1 0))
  (.and (all5 (Mu 4 3 2 ⇒ S 3 1 ⇒ Ad 2 4 0 ⇒ Mu 4 1 0))
  (all4 (Mu 3 2 1 ⇒ Mu 3 2 0 ⇒ L 1 0 ⇒ .bot)))))))

/-- `G y i` says that `y` gets the number `i`, and `C k` says that the counter is at least `k`.
Numbers above the counter are not used, different individuals get different numbers, and every
individual can get a number while the counter grows as slowly as possible. -/
def count : IFml :=
  .and (all3 (G 2 1 ⇒ L 0 1 ⇒ C 0))
  (.and (all4 (G 3 2 ⇒ G 1 0 ⇒ L 3 1 ⇒ .or (L 2 0) (L 0 2)))
  (all3 (S 1 0 ⇒ (.and (C 1) (.ex (G 3 0)) ⇒ C 0) ⇒ C 1)))

def arith : IFml := .and order (.and ring count)

/-- The counter is at least `1`. -/
def start : IFml := all2 (Z 1 ⇒ S 1 0 ⇒ C 0)

/-! ### A model of `arith` in which `start` fails

The worlds are finite sequences of numbers. In the world `σ` the individual `σ i` has the
number `i`, and the counter is the length of `σ`. -/

/-- Finite sequences, ordered by extension. -/
def seqs : Frame where
  W := List Nat
  R s t := ∃ x, s ++ x = t
  refl s := ⟨[], List.append_nil s⟩
  trans := by rintro _ _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x ++ y, by simp⟩

def seqVal : seqs.Val
  | _, 0, [x] => x = 0
  | _, 1, [x, y] => y = x + 1
  | _, 2, [x, y] => x < y
  | _, 3, [x, y, z] => x + y = z
  | _, 4, [x, y, z] => x * y = z
  | s, 5, [y, i] => (show List Nat from s)[i]? = some y
  | s, 6, [k] => k ≤ (show List Nat from s).length
  | _, _, _ => False

theorem seqVal_persistent : Persistent seqs seqVal := by
  rintro (s : List Nat) _ p xs ⟨(x : List Nat), rfl⟩ H
  match p, xs, H with
  | 0, [_], H => exact H
  | 1, [_, _], H => exact H
  | 2, [_, _], H => exact H
  | 3, [_, _, _], H => exact H
  | 4, [_, _, _], H => exact H
  | 5, [y, i], (H : s[i]? = some y) =>
    show (s ++ x)[i]? = some y
    obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.1 H
    rw [List.getElem?_append_left hi]; exact H
  | 6, [k], (H : k ≤ s.length) =>
    show k ≤ (s ++ x).length
    rw [List.length_append]; exact Nat.le_trans H (Nat.le_add_right _ _)

theorem not_qint_start : ¬ QInt (arith ⇒ start) := by
  intro h
  have h := qint_validOn h seqs seqVal seqVal_persistent ([] : List Nat) id
  refine absurd (h ([] : List Nat) (seqs.refl _) ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    _ (seqs.refl _) 0 _ (seqs.refl _) 1 _ (seqs.refl _) rfl _ (seqs.refl _) rfl) (Nat.not_succ_le_zero 0)
  · exact ⟨0, rfl⟩
  · exact fun _ _ x => ⟨x + 1, rfl⟩
  · intro _ _ x
    cases x with
    | zero => exact .inl rfl
    | succ x => exact .inr ⟨x, rfl⟩
  · intro _ _ x _ _ y _ _ (h : x < y) _ _ (h' : y = 0); omega
  · intro _ _ x _ _ y _ _ z _ _ (h : x = 0) _ _ (h' : z = y + 1); show x < z; omega
  · intro _ _ x _ _ y _ _ x' _ _ y' _ _ (h : x < y) _ _ (h1 : x' = x + 1) _ _ (h2 : y' = y + 1)
    show x' < y'; omega
  · intro _ _ x _ _ y _ _ x' _ _ y' _ _ (h : x' < y') _ _ (h1 : x' = x + 1) _ _ (h2 : y' = y + 1)
    show x < y; omega
  · intro _ _ x _ _ y _ _ z _ _ (h : x = 0) _ _ (h1 : y = 0) _ _ (h2 : z = 0)
    show x + y = z; omega
  · intro _ _ x _ _ y _ _ z _ _ x' _ _ z' _ _ (h : x + y = z) _ _ (h1 : x' = x + 1) _ _ (h2 : z' = z + 1)
    show x' + y = z'; omega
  · intro _ _ x _ _ y _ _ z _ _ y' _ _ z' _ _ (h : x + y = z) _ _ (h1 : y' = y + 1) _ _ (h2 : z' = z + 1)
    show x + y' = z'; omega
  · intro _ _ x _ _ y _ _ z _ _ z' _ _ (h : x + y = z) _ _ (h1 : x + y = z') _ _ (h2 : z < z'); omega
  · intro _ _ x _ _ y _ _ z _ _ (h1 : y = 0) _ _ (h2 : z = 0)
    show x * y = z; subst h1; subst h2; rfl
  · intro _ _ x _ _ y _ _ z _ _ y' _ _ z' _ _ (h : x * y = z) _ _ (h1 : y' = y + 1) _ _ (h2 : z + x = z')
    show x * y' = z'; subst h1; rw [Nat.mul_succ, h, h2]
  · intro _ _ x _ _ y _ _ z _ _ z' _ _ (h : x * y = z) _ _ (h1 : x * y = z') _ _ (h2 : z < z'); omega
  · intro _ _ y _ _ i _ _ k s _ (h : (show List Nat from s)[i]? = some y) t ht (h1 : k < i)
    obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.1 (seqVal_persistent s t 5 [y, i] ht h)
    show k ≤ (show List Nat from t).length
    omega
  · intro _ _ y _ _ i _ _ y' _ _ i' s _ (h : (show List Nat from s)[i]? = some y) t ht
      (h1 : (show List Nat from t)[i']? = some y') _ _ (h2 : y < y')
    have h : (show List Nat from t)[i]? = some y := seqVal_persistent s t 5 [y, i] ht h
    show i < i' ∨ i' < i
    refine Nat.lt_or_gt_of_ne fun e => ?_
    subst e
    rw [h] at h1
    have := Option.some.inj h1
    omega
  · intro _ _ y _ _ k _ _ k' _ _ (h : k' = k + 1) (s : List Nat) _ h1
    subst h
    show k ≤ s.length
    refine Classical.byContradiction fun hk => ?_
    have := h1 (s ++ List.replicate (k - s.length) y : List Nat) ⟨_, rfl⟩ ⟨?_, s.length, ?_⟩
    · have : k + 1 ≤ (s ++ List.replicate (k - s.length) y).length := this
      simp at this
      omega
    · show k ≤ (s ++ List.replicate (k - s.length) y).length
      simp; omega
    · show (s ++ List.replicate (k - s.length) y)[s.length]? = some y
      rw [List.getElem?_append_right (Nat.le_refl _)]
      simp [List.getElem?_replicate]
      omega


/-! ### What `arith` says at a world -/

open World

variable {r : Itp} {w v : World}

/-- The atom `p l` is true at all worlds above `w`. -/
def B (r : Itp) (p : Nat) (l : List U) (w : World) : Prop := ∀ v, Le w v → r p l v

theorem B.up {p : Nat} {l : List U} (h : B r p l w) (hv : Le w v) : B r p l v :=
  fun u hu => h u (hv.trans hu)

/-- The translation of `arith`, written out. -/
structure Th (r : Itp) (w : World) : Prop where
  z : ∃ x, w.D x ∧ B r 0 [x] w
  s : ∀ x, w.D x → ∃ y, w.D y ∧ B r 1 [x, y] w
  p : ∀ x, w.D x → B r 0 [x] w ∨ ∃ y, w.D y ∧ B r 1 [y, x] w
  l0 : ∀ x, w.D x → ∀ y, w.D y → B r 2 [x, y] w → B r 0 [y] w → False
  l1 : ∀ x, w.D x → ∀ y, w.D y → ∀ z, w.D z → B r 0 [x] w → B r 1 [y, z] w → B r 2 [x, z] w
  l2 : ∀ x, w.D x → ∀ y, w.D y → ∀ x', w.D x' → ∀ y', w.D y' →
    B r 2 [x, y] w → B r 1 [x, x'] w → B r 1 [y, y'] w → B r 2 [x', y'] w
  l3 : ∀ x, w.D x → ∀ y, w.D y → ∀ x', w.D x' → ∀ y', w.D y' →
    B r 2 [x', y'] w → B r 1 [x, x'] w → B r 1 [y, y'] w → B r 2 [x, y] w
  a0 : ∀ x, w.D x → ∀ y, w.D y → ∀ z, w.D z → B r 0 [x] w → B r 0 [y] w → B r 0 [z] w → B r 3 [x, y, z] w
  a1 : ∀ x, w.D x → ∀ y, w.D y → ∀ z, w.D z → ∀ x', w.D x' → ∀ z', w.D z' →
    B r 3 [x, y, z] w → B r 1 [x, x'] w → B r 1 [z, z'] w → B r 3 [x', y, z'] w
  a2 : ∀ x, w.D x → ∀ y, w.D y → ∀ z, w.D z → ∀ y', w.D y' → ∀ z', w.D z' →
    B r 3 [x, y, z] w → B r 1 [y, y'] w → B r 1 [z, z'] w → B r 3 [x, y', z'] w
  a3 : ∀ x, w.D x → ∀ y, w.D y → ∀ z, w.D z → ∀ z', w.D z' →
    B r 3 [x, y, z] w → B r 3 [x, y, z'] w → B r 2 [z, z'] w → False
  m0 : ∀ x, w.D x → ∀ y, w.D y → ∀ z, w.D z → B r 0 [y] w → B r 0 [z] w → B r 4 [x, y, z] w
  m1 : ∀ x, w.D x → ∀ y, w.D y → ∀ z, w.D z → ∀ y', w.D y' → ∀ z', w.D z' →
    B r 4 [x, y, z] w → B r 1 [y, y'] w → B r 3 [z, x, z'] w → B r 4 [x, y', z'] w
  m2 : ∀ x, w.D x → ∀ y, w.D y → ∀ z, w.D z → ∀ z', w.D z' →
    B r 4 [x, y, z] w → B r 4 [x, y, z'] w → B r 2 [z, z'] w → False
  g0 : ∀ y, w.D y → ∀ i, w.D i → ∀ k, w.D k → B r 5 [y, i] w → B r 2 [k, i] w → B r 6 [k] w
  g1 : ∀ y, w.D y → ∀ i, w.D i → ∀ y', w.D y' → ∀ i', w.D i' →
    B r 5 [y, i] w → B r 5 [y', i'] w → B r 2 [y, y'] w → B r 2 [i, i'] w ∨ B r 2 [i', i] w
  g2 : ∀ y, w.D y → ∀ k, w.D k → ∀ k', w.D k' → B r 1 [k, k'] w →
    (∀ v, Le w v → B r 6 [k] v ∧ (∃ i, v.D i ∧ B r 5 [y, i] v) → B r 6 [k'] v) → B r 6 [k] w

theorem th_of {g : Nat → U} (h : MS r (T arith) w g) : Th r w := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, ⟨h8, h9, h10, h11, h12, h13, h14⟩, h15, h16, h17⟩ := h
  have e := Le.refl w
  exact {
    z := h1
    s := fun x hx => h2 w e x hx
    p := fun x hx => h3 w e x hx
    l0 := fun x hx y hy a b => h4 w e x hx w e y hy w e a w e b
    l1 := fun x hx y hy z hz a b => h5 w e x hx w e y hy w e z hz w e a w e b
    l2 := fun x hx y hy z hz u hu a b c => h6 w e x hx w e y hy w e z hz w e u hu w e a w e b w e c
    l3 := fun x hx y hy z hz u hu a b c => h7 w e x hx w e y hy w e z hz w e u hu w e a w e b w e c
    a0 := fun x hx y hy z hz a b c => h8 w e x hx w e y hy w e z hz w e a w e b w e c
    a1 := fun x hx y hy z hz u hu t ht a b c => h9 w e x hx w e y hy w e z hz w e u hu w e t ht w e a w e b w e c
    a2 := fun x hx y hy z hz u hu t ht a b c => h10 w e x hx w e y hy w e z hz w e u hu w e t ht w e a w e b w e c
    a3 := fun x hx y hy z hz u hu a b c => h11 w e x hx w e y hy w e z hz w e u hu w e a w e b w e c
    m0 := fun x hx y hy z hz a b => h12 w e x hx w e y hy w e z hz w e a w e b
    m1 := fun x hx y hy z hz u hu t ht a b c => h13 w e x hx w e y hy w e z hz w e u hu w e t ht w e a w e b w e c
    m2 := fun x hx y hy z hz u hu a b c => h14 w e x hx w e y hy w e z hz w e u hu w e a w e b w e c
    g0 := fun x hx y hy z hz a b => h15 w e x hx w e y hy w e z hz w e a w e b
    g1 := fun x hx y hy z hz u hu a b c => h16 w e x hx w e y hy w e z hz w e u hu w e a w e b w e c
    g2 := fun x hx y hy z hz a b => h17 w e x hx w e y hy w e z hz w e a w e b }

/-- Translated formulas stay true when we move up. -/
theorem ms_up (r : Itp) : ∀ (a : IFml) {w v : World} {g : Nat → U}, Le w v → MS r (T a) w g → MS r (T a) v g
  | .atom _ _, _, _, _, h, H => fun u hu => H u (h.trans hu)
  | .bot, _, _, _, _, H => H
  | .and a b, _, _, _, h, H => ⟨ms_up r a h H.1, ms_up r b h H.2⟩
  | .or a b, _, _, _, h, H => H.imp (ms_up r a h) (ms_up r b h)
  | .imp _ _, _, _, _, h, H => fun u hu => H u (h.trans hu)
  | .all _, _, _, _, h, H => fun u hu => H u (h.trans hu)
  | .ex a, _, _, _, h, ⟨d, hd, H⟩ => ⟨d, h.dom d hd, ms_up r a h H⟩

/-! ### Numerals -/

/-- `x` is a numeral for the number `n`. -/
def Rep (r : Itp) (w : World) : Nat → U → Prop
  | 0, x => w.D x ∧ B r 0 [x] w
  | n + 1, x => w.D x ∧ ∃ y, Rep r w n y ∧ B r 1 [y, x] w

/-- `x` is an individual that is not a numeral. -/
def Non (r : Itp) (w : World) (x : U) : Prop := w.D x ∧ ∀ n, ¬ Rep r w n x

theorem Rep.mem : ∀ {n : Nat} {x : U}, Rep r w n x → w.D x
  | 0, _, h => h.1
  | _ + 1, _, h => h.1

theorem Rep.up (hv : Le w v) : ∀ {n : Nat} {x : U}, Rep r w n x → Rep r v n x
  | 0, _, h => ⟨hv.dom _ h.1, h.2.up hv⟩
  | _ + 1, _, ⟨h, y, hy, hs⟩ => ⟨hv.dom _ h, y, hy.up hv, hs.up hv⟩

theorem rep_or_non {x : U} (hx : w.D x) : (∃ n, Rep r w n x) ∨ Non r w x := by
  by_cases h : ∃ n, Rep r w n x
  · exact .inl h
  · exact .inr ⟨hx, fun n hn => h ⟨n, hn⟩⟩

namespace Th

variable (t : Th r w)
include t

theorem rep_ex : ∀ n, ∃ x, Rep r w n x
  | 0 => t.z
  | n + 1 => by
      obtain ⟨x, hx⟩ := rep_ex n
      obtain ⟨y, hy, h⟩ := t.s x hx.mem
      exact ⟨y, hy, x, hx, h⟩

/-- The order of the numerals is the order of the numbers. -/
theorem rep_lt : ∀ {a b : Nat} {x y : U}, Rep r w a x → Rep r w b y → (B r 2 [x, y] w ↔ a < b)
  | _, 0, x, y, hx, hy => ⟨fun h => (t.l0 x hx.mem y hy.1 h hy.2).elim, fun h => absurd h (Nat.not_lt_zero _)⟩
  | 0, _ + 1, x, y, hx, ⟨hy, y', hy', hs⟩ =>
      ⟨fun _ => Nat.succ_pos _, fun _ => t.l1 x hx.1 y' hy'.mem y hy hx.2 hs⟩
  | a + 1, b + 1, x, y, ⟨hx, x', hx', hs⟩, ⟨hy, y', hy', hs'⟩ => by
      refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ ((rep_lt hx' hy').trans Nat.succ_lt_succ_iff.symm)
      · exact t.l3 x' hx'.mem y' hy'.mem x hx y hy h hs hs'
      · exact t.l2 x' hx'.mem y' hy'.mem x hx y hy h hs hs'

theorem rep_uniq {a b : Nat} {x : U} (h1 : Rep r w a x) (h2 : Rep r w b x) : a = b := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · exact absurd ((t.rep_lt h1 h1).1 ((t.rep_lt h1 h2).2 h)) (Nat.lt_irrefl _)
  · exact h
  · exact absurd ((t.rep_lt h1 h1).1 ((t.rep_lt h2 h1).2 h)) (Nat.lt_irrefl _)

theorem non_pred {x : U} (h : Non r w x) : ∃ y, Non r w y ∧ B r 1 [y, x] w := by
  rcases t.p x h.1 with h' | ⟨y, hy, hs⟩
  · exact (h.2 0 ⟨h.1, h'⟩).elim
  · exact ⟨y, ⟨hy, fun n hn => h.2 (n + 1) ⟨h.1, y, hn, hs⟩⟩, hs⟩

/-- An individual that is not a numeral is larger than all numerals. -/
theorem non_lt : ∀ {n : Nat} {x y : U}, Rep r w n y → Non r w x → B r 2 [y, x] w
  | 0, x, y, hy, hx => by
      obtain ⟨x', hx', hs⟩ := t.non_pred hx
      exact t.l1 y hy.1 x' hx'.1 x hx.1 hy.2 hs
  | n + 1, x, y, ⟨hy, y', hy', hs'⟩, hx => by
      obtain ⟨x', hx', hs⟩ := t.non_pred hx
      exact t.l2 y' hy'.mem x' hx'.1 y hy x hx.1 (non_lt hy' hx') hs' hs

theorem not_non_lt : ∀ {n : Nat} {x y : U}, Rep r w n y → Non r w x → ¬ B r 2 [x, y] w
  | 0, x, y, hy, hx => fun h => t.l0 x hx.1 y hy.1 h hy.2
  | n + 1, x, y, ⟨hy, y', hy', hs'⟩, hx => fun h => by
      obtain ⟨x', hx', hs⟩ := t.non_pred hx
      exact not_non_lt hy' hx' (t.l3 x' hx'.1 y' hy'.mem x hx.1 y hy h hs hs')

/-- An individual below a numeral is a numeral. -/
theorem below {n : Nat} {x y : U} (hy : Rep r w n y) (hx : w.D x) (h : B r 2 [x, y] w) :
    ∃ m, m < n ∧ Rep r w m x := by
  rcases rep_or_non hx with ⟨m, hm⟩ | hx
  · exact ⟨m, (t.rep_lt hm hy).1 h, hm⟩
  · exact (t.not_non_lt hy hx h).elim

/-! ### Addition and multiplication -/

theorem add_pos : ∀ {a b : Nat} {x y z : U}, Rep r w a x → Rep r w b y → Rep r w (a + b) z → B r 3 [x, y, z] w
  | 0, 0, x, y, z, hx, hy, hz => t.a0 x hx.1 y hy.1 z hz.1 hx.2 hy.2 hz.2
  | 0, b + 1, x, y, z, hx, ⟨hy, y', hy', hs⟩, hz => by
      have hz : Rep r w ((0 + b) + 1) z := hz
      obtain ⟨hz, z', hz', hs'⟩ := hz
      exact t.a2 x hx.1 y' hy'.mem z' hz'.mem y hy z hz (add_pos hx hy' hz') hs hs'
  | a + 1, b, x, y, z, ⟨hx, x', hx', hs⟩, hy, hz => by
      rw [Nat.succ_add] at hz
      obtain ⟨hz, z', hz', hs'⟩ := hz
      exact t.a1 x' hx'.mem y hy.mem z' hz'.mem x hx z hz (add_pos hx' hy hz') hs hs'

theorem add_iff {a b c : Nat} {x y z : U} (hx : Rep r w a x) (hy : Rep r w b y) (hz : Rep r w c z) :
    B r 3 [x, y, z] w ↔ a + b = c := by
  constructor
  · intro h
    obtain ⟨z', hz'⟩ := t.rep_ex (a + b)
    have h' := t.add_pos hx hy hz'
    rcases Nat.lt_trichotomy (a + b) c with e | e | e
    · exact (t.a3 x hx.mem y hy.mem z' hz'.mem z hz.mem h' h ((t.rep_lt hz' hz).2 e)).elim
    · exact e
    · exact (t.a3 x hx.mem y hy.mem z hz.mem z' hz'.mem h h' ((t.rep_lt hz hz').2 e)).elim
  · rintro rfl
    exact t.add_pos hx hy hz

theorem mul_pos : ∀ {a b : Nat} {x y z : U}, Rep r w a x → Rep r w b y → Rep r w (a * b) z → B r 4 [x, y, z] w
  | _, 0, x, y, z, hx, hy, hz => t.m0 x hx.mem y hy.1 z hz.mem hy.2 hz.2
  | a, b + 1, x, y, z, hx, ⟨hy, y', hy', hs⟩, hz => by
      obtain ⟨z', hz'⟩ := t.rep_ex (a * b)
      exact t.m1 x hx.mem y' hy'.mem z' hz'.mem y hy z hz.mem (mul_pos hx hy' hz') hs (t.add_pos hz' hx hz)

theorem mul_iff {a b c : Nat} {x y z : U} (hx : Rep r w a x) (hy : Rep r w b y) (hz : Rep r w c z) :
    B r 4 [x, y, z] w ↔ a * b = c := by
  constructor
  · intro h
    obtain ⟨z', hz'⟩ := t.rep_ex (a * b)
    have h' := t.mul_pos hx hy hz'
    rcases Nat.lt_trichotomy (a * b) c with e | e | e
    · exact (t.m2 x hx.mem y hy.mem z' hz'.mem z hz.mem h' h ((t.rep_lt hz' hz).2 e)).elim
    · exact e
    · exact (t.m2 x hx.mem y hy.mem z hz.mem z' hz'.mem h h' ((t.rep_lt hz hz').2 e)).elim
  · rintro rfl
    exact t.mul_pos hx hy hz

end Th

/-! ### The numerals can be defined by a modal formula -/

/-- Every individual of `v` has a number below `d`. -/
def Full (r : Itp) (d : U) (v : World) : Prop :=
  ∀ y, v.D y → ∃ i, v.D i ∧ B r 2 [i, d] v ∧ B r 5 [y, i] v

/-- If `d` is a numeral, then it is impossible that every individual has a number below `d`. -/
theorem not_full (t : Th r w) {n : Nat} {d : U} (hd : Rep r w n d) : ¬ Full r d w := by
  intro h
  -- The numerals for `0, …, n` have `n + 1` different numbers.
  have key : ∀ m, ∃ k, k < n ∧ ∃ y i, Rep r w m y ∧ Rep r w k i ∧ B r 5 [y, i] w := fun m => by
    obtain ⟨y, hy⟩ := t.rep_ex m
    obtain ⟨i, hi, hid, hg⟩ := h y hy.mem
    obtain ⟨k, hk, hik⟩ := t.below hd hi hid
    exact ⟨k, hk, y, i, hy, hik, hg⟩
  let f : Nat → Nat := fun m => (key m).choose
  have hf : ∀ m, f m < n ∧ ∃ y i, Rep r w m y ∧ Rep r w (f m) i ∧ B r 5 [y, i] w := fun m => (key m).choose_spec
  have inj : ∀ a b, a < b → f a ≠ f b := fun a b hab e => by
    obtain ⟨_, y, i, hy, hi, hg⟩ := hf a
    obtain ⟨_, y', i', hy', hi', hg'⟩ := hf b
    rcases t.g1 y hy.mem i hi.mem y' hy'.mem i' hi'.mem hg hg' ((t.rep_lt hy hy').2 hab) with h | h
    · exact absurd ((t.rep_lt hi hi').1 h) (e ▸ Nat.lt_irrefl _)
    · exact absurd ((t.rep_lt hi' hi).1 h) (e ▸ Nat.lt_irrefl _)
  obtain ⟨x, hx, hx'⟩ := Rw.exists_not_mem ((List.range (n + 1)).map f) (List.range n)
    (List.pairwise_map.2 (List.pairwise_lt_range.imp fun h => inj _ _ h)) (by simp)
  obtain ⟨m, _, rfl⟩ := List.mem_map.1 hx
  exact hx' (List.mem_range.2 (hf m).1)

/-- In the frame of the canonical model a property that can be given to all individuals one
after another can be given to all individuals at the same time. In step `n` the world has the
property `P n`. -/
theorem all_at_once {P : Nat → World → Prop} {K : U → World → Prop}
    (up : ∀ {y u v}, Le u v → K y u → K y v)
    (step : ∀ n v, P n v → ∀ y, v.D y → ∃ u, Le v u ∧ P (n + 1) u ∧ K y u) (w : World) (hw : P 0 w) :
    ∃ s, Le w s ∧ ∀ y, s.D y → K y s := by
  -- `H n` lists the worlds up to step `n`, and then it is constant.
  let nx : ∀ n, {v // P n v} → U → {v // P (n + 1) v} := fun n v y =>
    open Classical in if h : v.1.D y then ⟨(step n v.1 v.2 y h).choose, (step n v.1 v.2 y h).choose_spec.2.1⟩
    else ⟨(step n v.1 v.2 _ (v.1.enum_mem 0)).choose, (step n v.1 v.2 _ (v.1.enum_mem 0)).choose_spec.2.1⟩
  have nx_le : ∀ n v y, Le v.1 (nx n v y).1 := fun n v y => by
    by_cases h : v.1.D y
    · simp only [nx, dite_eq_left h]; exact (step n v.1 v.2 y h).choose_spec.1
    · simp only [nx, dite_eq_right h]; exact (step n v.1 v.2 _ (v.1.enum_mem 0)).choose_spec.1
  have nx_K : ∀ n v y, v.1.D y → K y (nx n v y).1 := fun n v y h => by
    simp only [nx, dite_eq_left h]; exact (step n v.1 v.2 y h).choose_spec.2.2
  let St := fun n => (Nat → World) × {v // P n v}
  let H : ∀ n, St n := fun n => Nat.rec (motive := St) (fun _ => w, ⟨w, hw⟩)
    (fun n s =>
      let v := nx n s.2 ((s.1 (unp n).1).enum (unp n).2)
      (fun i => if i ≤ n then s.1 i else v.1, v)) n
  let c : Nat → World := fun n => (H n).2.1
  let y : Nat → U := fun n => ((H n).1 (unp n).1).enum (unp n).2
  have hs : ∀ n, (H (n + 1)).2 = nx n (H n).2 (y n) := fun _ => rfl
  have hc : ∀ n, Le (c n) (c (n + 1)) := fun n => by
    show Le _ (H (n + 1)).2.1
    rw [hs]; exact nx_le _ _ _
  have old : ∀ n i, i ≤ n → (H n).1 i = c i := by
    intro n
    induction n with
    | zero => intro i hi; rw [Nat.le_zero.1 hi]; rfl
    | succ n ih =>
      intro i hi
      show (if i ≤ n then (H n).1 i else (H (n + 1)).2.1) = c i
      by_cases h : i ≤ n
      · rw [ite_eq_left h]; exact ih i h
      · rw [ite_eq_right h]
        have : i = n + 1 := by omega
        rw [this]
  have small : ∀ n, (unp n).1 + (unp n).2 ≤ n := by
    intro n
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      have e : unp (n + 1) = match unp n with | (0, b) => (b + 1, 0) | (a + 1, b) => (a, b + 1) := rfl
      rw [e]
      revert ih
      match unp n with
      | (0, b) => intro ih; have ih : 0 + b ≤ n := ih; show b + 1 + 0 ≤ n + 1; omega
      | (a + 1, b) => intro ih; have ih : a + 1 + b ≤ n := ih; show a + (b + 1) ≤ n + 1; omega
  refine ⟨union c hc, le_union c hc 0, fun u hu => ?_⟩
  obtain ⟨i, hi⟩ := mem_union hu
  obtain ⟨m, hm⟩ := ((c i).enum_iff u).1 hi
  obtain ⟨n, hn⟩ := unp_surj i m
  have hin : i ≤ n := by have := small n; rw [hn] at this; exact Nat.le_trans (Nat.le_add_right _ _) this
  have hy : y n = u := by
    show ((H n).1 (unp n).1).enum (unp n).2 = u
    rw [hn]
    show ((H n).1 i).enum m = u
    rw [old n i hin, hm]
  have mono : ∀ {i j}, i ≤ j → Le (c i) (c j) := fun h => by
    induction h with
    | refl => exact Le.refl _
    | step _ ih => exact ih.trans (hc _)
  refine up (le_union c hc (n + 1)) ?_
  show K u (H (n + 1)).2.1
  rw [hs, hy]
  exact nx_K _ _ _ ((mono hin).dom _ hi)

/-- If `d` is not a numeral, and if the counter is not yet at `1`, then there is a world above
in which every individual has a number below `d`. -/
theorem exists_full {g : Nat → U} (ha : MS r (T arith) w g) {d : U} (hd : Non r w d) {c : Nat → U}
    (hc0 : Rep r w 0 (c 0)) (hc : ∀ n, w.D (c n) ∧ B r 1 [c n, c (n + 1)] w) (h1 : ¬ B r 6 [c 1] w) :
    ∃ s, Le w s ∧ Full r d s := by
  have t := th_of ha
  have rep : ∀ n, Rep r w n (c n) := fun n => by
    induction n with
    | zero => exact hc0
    | succ n ih => exact ⟨(hc _).1, _, ih, (hc n).2⟩
  refine all_at_once (P := fun n v => Le w v ∧ ¬ B r 6 [c (n + 1)] v)
    (K := fun y v => ∃ i, v.D i ∧ B r 2 [i, d] v ∧ B r 5 [y, i] v)
    (fun hv ⟨i, h1, h2, h3⟩ => ⟨i, hv.dom _ h1, h2.up hv, h3.up hv⟩) ?_ w ⟨Le.refl w, h1⟩
  rintro n v ⟨hwv, hn⟩ y hy
  have tv := th_of (ms_up r arith hwv ha)
  -- Let `y` get a number while the counter goes up by one.
  obtain ⟨u, hvu, hk, ⟨i, hi, hg⟩, hu⟩ : ∃ u, Le v u ∧ B r 6 [c (n + 1)] u ∧
      (∃ i, u.D i ∧ B r 5 [y, i] u) ∧ ¬ B r 6 [c (n + 2)] u := by
    refine Classical.byContradiction fun hc' => hn (tv.g2 y hy (c (n + 1)) (hwv.dom _ (hc _).1) (c (n + 2))
      (hwv.dom _ (hc _).1) ((hc _).2.up hwv) fun u hu h => Classical.byContradiction fun h' => hc' ⟨u, hu, h.1, h.2, h'⟩)
  have hwu := hwv.trans hvu
  have tu := th_of (ms_up r arith hwu ha)
  have hcu : ∀ n, Rep r u n (c n) := fun n => (rep n).up hwu
  -- This number is a numeral, since the counter is still finite.
  have hi' : ∃ m, Rep r u m i := (rep_or_non hi).resolve_right fun h =>
    hu (tu.g0 y (hvu.dom _ hy) i hi (c (n + 2)) (hcu _).mem hg (tu.non_lt (hcu _) h))
  obtain ⟨m, hm⟩ := hi'
  -- The individual `d` is still not a numeral.
  have hdu : Non r u d := ⟨hwu.dom _ hd.1, fun l hl =>
    absurd ((tu.rep_lt (hcu l) hl).1 ((t.non_lt (rep l) hd).up hwu)) (Nat.lt_irrefl _)⟩
  exact ⟨u, hvu, ⟨hwu, hu⟩, i, hi, tu.non_lt hm hdu, hg⟩

end Ar

/-- The modal formula `¬◇∀y∃i(□L i d ∧ □G y i)`, where `d` is the variable `0`. -/
def Std : MFml := .box (.neg (.all (.ex (.and (.box (.atom 2 [0, 2])) (.box (.atom 5 [1, 0]))))))

namespace Ar

open World

variable {r : Itp} {w : World}

/-- **The numerals are defined by `Std`.** This holds at every world where the translation of
`arith` is true, but the translation of `start` is not, and for every interpretation. -/
theorem std_iff {g : Nat → U} (ha : MS r (T arith) w g) (hs : ¬ MS r (T start) w g) {d : U} (hd : w.D d)
    (h : Nat → U) : MS r Std w (cons d h) ↔ ∃ n, Rep r w n d := by
  constructor
  · intro hstd
    refine (rep_or_non hd).resolve_right fun hn => ?_
    -- Go to a world where the counter is not yet at `1`.
    obtain ⟨v, hv, x, hx, y, hy, hz, hxy, hy1⟩ : ∃ v, Le w v ∧ ∃ x, v.D x ∧ ∃ y, v.D y ∧ B r 0 [x] v ∧
        B r 1 [x, y] v ∧ ¬ B r 6 [y] v := by
      refine Classical.byContradiction fun hc => hs ?_
      intro v1 h1 x hx v2 h2 y hy v3 h3 hz v4 h4 hxy
      refine Classical.byContradiction fun h' => hc ⟨v4, h1.trans (h2.trans (h3.trans h4)), x,
        (h2.trans (h3.trans h4)).dom _ hx, y, (h3.trans h4).dom _ hy, B.up hz h4, hxy, h'⟩
    have hav := ms_up r arith hv ha
    have t := th_of ha
    have tv := th_of hav
    -- A sequence of numerals that begins with `x` and `y`.
    let nx : {u // v.D u} → {u // v.D u} := fun u => ⟨(tv.s u.1 u.2).choose, (tv.s u.1 u.2).choose_spec.1⟩
    let c' : Nat → {u // v.D u} := fun n => Nat.rec ⟨y, hy⟩ (fun _ u => nx u) n
    let c : Nat → U := fun n => match n with | 0 => x | n + 1 => (c' n).1
    have hc : ∀ n, v.D (c n) ∧ B r 1 [c n, c (n + 1)] v := fun n => by
      cases n with
      | zero => exact ⟨hx, hxy⟩
      | succ n => exact ⟨(c' n).2, (tv.s (c' n).1 (c' n).2).choose_spec.2⟩
    have hdv : Non r v d := ⟨hv.dom _ hd, fun n h' => by
      obtain ⟨u, hu⟩ := t.rep_ex n
      exact absurd ((tv.rep_lt (hu.up hv) h').1 ((t.non_lt hu hn).up hv)) (Nat.lt_irrefl _)⟩
    obtain ⟨s, hs', hf⟩ := exists_full hav hdv (c := c) ⟨hx, hz⟩ hc hy1
    exact hstd s (hv.trans hs') hf
  · rintro ⟨n, hn⟩ v hv hf
    exact not_full (th_of (ms_up r arith hv ha)) (hn.up hv) hf

end Ar

/-! ## Arithmetic -/

/-- Formulas of arithmetic with addition and multiplication. Zero, one and equality can be
defined. -/
inductive AFml where
  | add (x y z : Nat)
  | mul (x y z : Nat)
  | bot
  | imp (a b : AFml)
  | all (a : AFml)

namespace AFml

/-- Truth in the natural numbers. -/
def Holds : AFml → (Nat → Nat) → Prop
  | add x y z, e => e x + e y = e z
  | mul x y z, e => e x * e y = e z
  | bot, _ => False
  | imp a b, e => a.Holds e → b.Holds e
  | all a, e => ∀ n, a.Holds (cons n e)

/-- All free variables are smaller than `n`. -/
def Below : Nat → AFml → Prop
  | n, add x y z => x < n ∧ y < n ∧ z < n
  | n, mul x y z => x < n ∧ y < n ∧ z < n
  | _, bot => True
  | n, imp a b => a.Below n ∧ b.Below n
  | n, all a => a.Below (n + 1)

/-- A sentence has no free variables. -/
abbrev Sentence (a : AFml) : Prop := a.Below 0

/-- `a` is true in the natural numbers. -/
def True (a : AFml) : Prop := a.Holds fun _ => 0

/-- The modal formula that expresses `a`. The quantifiers are restricted to `Std`. -/
def tr : AFml → MFml
  | add x y z => .box (.atom 3 [x, y, z])
  | mul x y z => .box (.atom 4 [x, y, z])
  | bot => .bot
  | imp a b => .imp a.tr b.tr
  | all a => .all (.imp Std a.tr)

/-- If `T arith` is true and `T start` is not, then `a` holds. -/
def enc (a : AFml) : MFml := .imp (T Ar.arith) (.imp (.neg (T Ar.start)) a.tr)

end AFml

open World Ar in
/-- The formula `tr a` says that `a` is true in the natural numbers. -/
theorem tr_iff {r : Itp} {w : World} {g0 : Nat → U} (ha : MS r (T arith) w g0) (hs : ¬ MS r (T start) w g0) :
    ∀ (a : AFml) {n : Nat} {g : Nat → U} {e : Nat → Nat}, a.Below n → (∀ i, i < n → Rep r w (e i) (g i)) →
      (MS r a.tr w g ↔ a.Holds e)
  | .add _ _ _, _, _, _, hb, h => (th_of ha).add_iff (h _ hb.1) (h _ hb.2.1) (h _ hb.2.2)
  | .mul _ _ _, _, _, _, hb, h => (th_of ha).mul_iff (h _ hb.1) (h _ hb.2.1) (h _ hb.2.2)
  | .bot, _, _, _, _, _ => Iff.rfl
  | .imp a b, _, _, _, hb, h => imp_congr (tr_iff ha hs a hb.1 h) (tr_iff ha hs b hb.2 h)
  | .all a, n, g, e, hb, h => by
      have ih : ∀ m d, Rep r w m d → (MS r a.tr w (cons d g) ↔ a.Holds (cons m e)) := fun m d hd =>
        tr_iff ha hs a (n := n + 1) hb fun i hi => by
          cases i with
          | zero => exact hd
          | succ i => exact h i (Nat.lt_of_succ_lt_succ hi)
      constructor
      · intro H m
        obtain ⟨d, hd⟩ := (th_of ha).rep_ex m
        exact (ih m d hd).1 (H d hd.mem ((std_iff ha hs hd.mem g).2 ⟨m, hd⟩))
      · intro H d hd hstd
        obtain ⟨m, hm⟩ := (std_iff ha hs hd g).1 hstd
        exact (ih m d hm).2 (H m)

/-- If the sentence `a` is true, then `enc a` belongs to `FL`. -/
theorem fl_enc {a : AFml} (ha : a.Sentence) (h : a.True) : FL a.enc := fun _ _ _ _ h1 h2 =>
  (tr_iff h1 h2 a ha fun _ hi => absurd hi (Nat.not_lt_zero _)).2 h

/-- **No modal companion of `QInt` contains both `enc a` and `enc (¬a)`.** -/
theorem enc_incompatible {M : MFml → Prop} (hM : PLogic M) (hc : IsModalCompanion M QInt) (a : AFml)
    (h1 : M a.enc) (h2 : M (AFml.imp a .bot).enc) : False := by
  -- `A → (¬S → t)` and `A → (¬S → ¬t)` give `A → S`.
  have taut : ∀ A S t : MFml, QS4 (.imp (.imp A (.imp (.neg S) t))
      (.imp (.imp A (.imp (.neg S) (.imp t .bot))) (.imp A S))) := by
    intro A S t
    refine (calcQ fun _ => False).prf_of_mcs fun N => ?_
    have im : ∀ a b : MFml, N.S (.imp a b) ↔ (N.S a → N.S b) := fun a b => N.imp
    have hb : ¬ N.S .bot := N.cons
    simp only [im]
    exact fun h1 h2 hA => Classical.byContradiction fun hS => hb (h2 hA (fun h => (hS h).elim) (h1 hA fun h => (hS h).elim))
  have h := hM.mp (hM.mp (hM.qs4 (taut _ _ _)) h1) h2
  exact Ar.not_qint_start ((hc _).2 (hM.nec h))

/-- The logic `FL` contains `enc a` if and only if the sentence `a` is true. So the set of true
sentences can be read off from `FL`, and `FL` is not recursively enumerable. The union of the logics
`QLKurN n` is contained in `FL` and it is recursively enumerable, so it is not a maximal modal
companion. -/
theorem fl_enc_iff {a : AFml} (ha : a.Sentence) : FL a.enc ↔ a.True := by
  refine ⟨fun h => Classical.byContradiction fun hn => ?_, fl_enc ha⟩
  exact enc_incompatible fl_logic fl_companion a h (fl_enc (a := .imp a .bot) (And.intro ha trivial) hn)

/-- If the sentence `a` is true, then `QS4` with the axiom `enc a` is a modal companion. -/
theorem companion_of_true {a : AFml} (ha : a.Sentence) (h : a.True) : IsModalCompanion (Gen a.enc) QInt :=
  companion_between (gen_logic _) (fun _ => Gen.least fl_logic (fl_enc ha h)) fl_companion

/-- `G` is the greatest modal companion of `QInt`. -/
structure Greatest (G : MFml → Prop) : Prop where
  logic : PLogic G
  companion : IsModalCompanion G QInt
  greatest : ∀ M, PLogic M → IsModalCompanion M QInt → ∀ a, M a → G a

/-- **If `QInt` had a greatest modal companion, then truth in arithmetic could be defined in
arithmetic:** a sentence `a` would be true if and only if `QS4` with the axiom `enc a` is a modal
companion of `QInt`. -/
theorem true_iff_companion {G : MFml → Prop} (hG : Greatest G) {a : AFml} (ha : a.Sentence) :
    a.True ↔ IsModalCompanion (Gen a.enc) QInt := by
  refine ⟨companion_of_true ha, fun h => Classical.byContradiction fun hn => ?_⟩
  have hn : (AFml.imp a .bot).True := hn
  exact enc_incompatible hG.logic hG.companion a (hG.greatest _ (gen_logic _) h _ .ax)
    (hG.greatest _ (gen_logic _) (companion_of_true (a := .imp a .bot) (And.intro ha trivial) hn) _ .ax)

end QGrzCompanion
