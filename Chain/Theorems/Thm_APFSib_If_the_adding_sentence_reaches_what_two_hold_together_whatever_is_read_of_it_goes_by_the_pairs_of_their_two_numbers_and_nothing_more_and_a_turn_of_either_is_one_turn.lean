/-
name: APFSib_If_the_adding_sentence_reaches_what_two_hold_together_whatever_is_read_of_it_goes_by_the_pairs_of_their_two_numbers_and_nothing_more_and_a_turn_of_either_is_one_turn
title: If the adding sentence reaches what two hold together, whatever is read of it goes by the pairs of their two numbers and nothing more, and a turn of either is one turn
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, nowhere at all (Closet sib/Research/Nowhere_at_all_2026-12-23), 23 December 2026, 14:43. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. beside, its_number, one_turn: each mark of the one's with each of the other's, on a ring that is both of theirs.
 2. P10_of_a_family_of_pairs, every_sum: for sums of pairs, and every sum occurs.
 3. copies_pass, copies_of, from_each_alone, each_alone_is_not_enough_for_sums: said of each family alone it settles single pairs.
 4. a_chance_is_read_so, voids_answer, two_trials_give_the_pair: what is read need not add, and Void 039's answer is a reading of the pair.
note: The author's meaning is that a family which keeps no record of its members keeps none anywhere. It is not an install. The words "on a ring that is both of theirs" carry the shared turn, so this is not P10 from less. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_WhatTwoHoldTogetherAsAFamilyOfPairsAndReadingOnlyThroughMultiplicity
import Theorems.Thm_APFSib_If_what_two_hold_together_is_only_the_rings_that_both_own_a_turn_of_either_is_one_and_the_same_turn_for_any_reader_and_with_what_is_read_adding_P10s_two_sentences_follow
import Definitions.Def_APFSib_AReadingOfWhatTwoHoldTogether

set_option autoImplicit false

namespace APFSib.Nowhere

open APFSib.Proposition APFSib.ThisIsAdditivity APFSib.PutTogether APFSib.TheCalculussRing

variable {W V₀ V₁ X : Type} [DecidableEq W] [DecidableEq V₀] [DecidableEq V₁]

omit [DecidableEq V₀] [DecidableEq V₁] in
theorem none (t : Family V₁) : together (0 : Family V₀) t = 0 := by simp [together]

omit [DecidableEq V₀] [DecidableEq V₁] in
theorem none' (s : Family V₀) : together s (0 : Family V₁) = 0 := by simp [together]

omit [DecidableEq V₀] [DecidableEq V₁] in
theorem beside (s s' : Family V₀) (t : Family V₁) : together (s + s') t = together s t + together s' t := by
  simp [together, Multiset.add_product]

omit [DecidableEq V₀] [DecidableEq V₁] in
theorem beside' (s : Family V₀) (t t' : Family V₁) : together s (t + t') = together s t + together s t' := by
  simp [together, Multiset.product_add]

omit [DecidableEq V₀] [DecidableEq V₁] in
theorem one_with (a : Kind V₀) (t : Family V₁) : together {a} t = t.map fun n => ((a.1, n.1), on a.2 n.2) := by
  rw [together, ← Multiset.cons_zero, Multiset.cons_product]; simp

theorem number_add (s t : Family W) : number (s + t) = number s + number t := by funext i; simp [number]

theorem number_zero : number (0 : Family W) = 0 := by funext i; simp [number]

theorem number_one (i j : W) (q : Stand) : number ({(i, q)} : Family W) j = if i = j then num q else 0 := by simp [number]

/-- **1. Its number is the pair of their two numbers.** This is a count, and nothing is supposed. -/
theorem its_number (s : Family V₀) (t : Family V₁) (k : V₀) (l : V₁) : number (together s t) (k, l) = number s k * number t l := by
  have m : ∀ x y : Stand, num (on x y) = num x * num y := by decide
  induction s using Multiset.induction_on with
  | empty => simp [none, number_zero]
  | cons a s ih =>
    rw [← Multiset.singleton_add, beside, number_add, number_add, Pi.add_apply, Pi.add_apply, ih, add_mul]
    congr 1
    obtain ⟨i, x⟩ := a
    clear ih
    induction t using Multiset.induction_on with
    | empty => simp [none', number_zero]
    | cons b t ih =>
      rw [← Multiset.singleton_add, beside', number_add, number_add, Pi.add_apply, Pi.add_apply, ih, mul_add]
      congr 1
      obtain ⟨j, y⟩ := b
      have : together ({(i, x)} : Family V₀) ({(j, y)} : Family V₁) = {((i, j), on x y)} := by simp [together]
      rw [this, number_one, number_one, number_one, m]
      by_cases h : i = k <;> by_cases h' : j = l <;> simp [h, h']

omit [DecidableEq V₀] [DecidableEq V₁] in
/-- **2. A turn of either is the same turn of what they hold together.** The two are one family, so nothing at all can tell them apart. -/
theorem one_turn (s : Family V₀) (t : Family V₁) : together (stepped s) t = together s (stepped t) := by
  have o : ∀ x y : Stand, on (knock x) y = on x (knock y) := by decide
  induction s using Multiset.induction_on with
  | empty => simp [none, stepped]
  | cons a s ih =>
    have e : stepped (a ::ₘ s) = {(a.1, knock a.2)} + stepped s := by simp [stepped]
    rw [e, beside, ih, ← Multiset.singleton_add, beside]
    rw [one_with, one_with, stepped, Multiset.map_map]
    exact congrArg (· + _) (Multiset.map_congr rfl fun n _ => by simp [o])

/-- **3. P10, both sentences, from the installed sentence said of a family of pairs.** Any number of pairs side by side; the reading may be of any
kind. It goes by the sum of the pairs of their numbers and by nothing more; and a turn of the first in every pair is a turn of the second. -/
theorem P10_of_a_family_of_pairs (R : Family (V₀ × V₁) → X) (h : OnlyThrough R) :
    (∀ P Q : List (Family V₀ × Family V₁),
      (∀ k l, (P.map fun p => number p.1 k * number p.2 l).sum = (Q.map fun p => number p.1 k * number p.2 l).sum) →
      R (P.map fun p => together p.1 p.2).sum = R (Q.map fun p => together p.1 p.2).sum) ∧
    ∀ P : List (Family V₀ × Family V₁),
      R (P.map fun p => together (stepped p.1) p.2).sum = R (P.map fun p => together p.1 (stepped p.2)).sum := by
  have sums : ∀ (P : List (Family V₀ × Family V₁)) k l,
      number (P.map fun p => together p.1 p.2).sum (k, l) = (P.map fun p => number p.1 k * number p.2 l).sum := fun P k l => by
    induction P with
    | nil => simp [number_zero]
    | cons p P ih => simp only [List.map_cons, List.sum_cons, number_add, Pi.add_apply, ih, its_number]
  refine ⟨fun P Q e => h _ _ (funext fun ⟨k, l⟩ => by rw [sums, sums]; exact e k l), fun P => ?_⟩
  simp only [one_turn]

theorem some_family [Fintype W] (u : W → GaussianInt) : ∃ s : Family W, number s = u := by
  have one : ∀ (i : W) (z : GaussianInt), ∃ s : Family W, number s = Pi.single i z := by
    intro i
    have add : ∀ z z', (∃ s : Family W, number s = Pi.single i z) → (∃ s : Family W, number s = Pi.single i z') →
        ∃ s : Family W, number s = Pi.single i (z + z') := by
      rintro z z' ⟨s, e⟩ ⟨s', e'⟩; exact ⟨s + s', by rw [number_add, e, e', Pi.single_add]⟩
    have q : ∀ q : Stand, ∃ s : Family W, number s = Pi.single i (num q) := fun q => ⟨{(i, q)}, by
      funext j; rw [number_one, Pi.single_apply]; by_cases h : i = j
      · simp [h]
      · rw [if_neg h, if_neg (Ne.symm h)]⟩
    have many : ∀ (z : GaussianInt), (∃ s : Family W, number s = Pi.single i z) → (∃ s : Family W, number s = Pi.single i (-z)) →
        ∀ n : ℤ, ∃ s : Family W, number s = Pi.single i ((n : GaussianInt) * z) := by
      intro z p m n
      induction n using Int.induction_on with
      | zero => exact ⟨0, by simp [number_zero]⟩
      | succ n ih => have := add _ _ ih p; convert this using 4; push_cast; ring
      | pred n ih => have := add _ _ ih m; convert this using 4; push_cast; ring
    intro z
    have a := many 1 (q rest) (by have := q (true, true); rwa [show num (true, true) = -1 by decide] at this) z.re
    have b := many ⟨0, 1⟩ (by have := q (true, false); rwa [show num (true, false) = ⟨0, 1⟩ by decide] at this)
      (by have := q (false, true); rwa [show num (false, true) = -⟨0, 1⟩ by decide] at this) z.im
    have c := add _ _ a b
    convert c using 4
    ext <;> simp
  choose f hf using one
  refine ⟨∑ i, f i (u i), ?_⟩
  have s : ∀ S : Finset W, number (∑ i ∈ S, f i (u i)) = ∑ i ∈ S, Pi.single i (u i) := by
    intro S; induction S using Finset.induction_on with
    | empty => simp [number_zero]
    | insert a S n ih => rw [Finset.sum_insert n, Finset.sum_insert n, number_add, hf, ih]
  rw [s]; exact Finset.univ_sum_single u

/-- **4. And every sum of pairs is held by some family of pairs.** Nothing on P10's list is left out. -/
theorem every_sum [Fintype V₀] [Fintype V₁] (c : V₀ → V₁ → GaussianInt) :
    ∃ P : List (Family V₀ × Family V₁), ∀ k l, number (P.map fun p => together p.1 p.2).sum (k, l) = c k l := by
  have h : ∀ k : V₀, ∃ p : Family V₀ × Family V₁, number p.1 = Pi.single k 1 ∧ number p.2 = c k := fun k => by
    obtain ⟨s, e⟩ := some_family (Pi.single k 1 : V₀ → GaussianInt); obtain ⟨t, e'⟩ := some_family (c k); exact ⟨(s, t), e, e'⟩
  choose p a b using h
  refine ⟨(Finset.univ : Finset V₀).toList.map p, fun k l => ?_⟩
  have g : ∀ L : List V₀, number ((L.map p).map fun p => together p.1 p.2).sum (k, l) = (L.map fun i => (Pi.single i (1 : GaussianInt) : V₀ → _) k * c i l).sum := by
    intro L; induction L with
    | nil => simp [number_zero]
    | cons i L ih => simp only [List.map_cons, List.sum_cons, number_add, Pi.add_apply, ih, its_number, a, b]
  rw [g, Finset.sum_map_toList, Finset.sum_eq_single k (fun i _ n => by rw [Pi.single_eq_of_ne (Ne.symm n), zero_mul]) (by simp), Pi.single_eq_same, one_mul]

theorem number_copies (c : Multiset Stand) (s : Family W) (i : W) : number (copies c s) i = (c.map num).sum * number s i := by
  have m : ∀ x y : Stand, num (on x y) = num x * num y := by decide
  have one : ∀ q : Stand, number (s.map fun m => (m.1, on q m.2)) i = num q * number s i := fun q => by
    induction s using Multiset.induction_on with
    | empty => simp [number_zero]
    | cons a s ih =>
      rw [Multiset.map_cons, number_cons, number_cons, ih, mul_add]; by_cases h : a.1 = i <;> simp [h, m]
  induction c using Multiset.induction_on with
  | empty => simp [copies, number_zero]
  | cons q c ih =>
    have : copies (q ::ₘ c) s = (s.map fun m => (m.1, on q m.2)) + copies c s := by simp [copies]
    rw [this, number_add, Pi.add_apply, ih, one, Multiset.map_cons, Multiset.sum_cons, add_mul]

omit [DecidableEq V₀] [DecidableEq V₁] in
theorem copies_pass (c : Multiset Stand) (s : Family V₀) (t : Family V₁) : together (copies c s) t = together s (copies c t) := by
  have o : ∀ q x y : Stand, on (on q x) y = on x (on q y) := by decide
  have one : ∀ q : Stand, together (s.map fun m => (m.1, on q m.2)) t = together s (t.map fun m => (m.1, on q m.2)) := fun q => by
    induction s using Multiset.induction_on with
    | empty => simp [none]
    | cons a s ih =>
      rw [Multiset.map_cons, ← Multiset.singleton_add, beside, ih, ← Multiset.singleton_add, beside]
      rw [one_with, one_with, Multiset.map_map]
      exact congrArg (· + _) (Multiset.map_congr rfl fun n _ => by simp [o])
  induction c using Multiset.induction_on with
  | empty => simp [copies, none, none']
  | cons q c ih =>
    have e : ∀ {W : Type} (s : Family W), copies (q ::ₘ c) s = (s.map fun m => (m.1, on q m.2)) + copies c s := fun s => by simp [copies]
    rw [e, e, beside, beside', ih, one]

theorem copies_of (z : GaussianInt) : ∃ c : Multiset Stand, (c.map num).sum = z := by
  obtain ⟨s, e⟩ := some_family (W := Unit) fun _ => z
  refine ⟨s.map Prod.snd, ?_⟩
  have := congrFun e (); simpa [number, Multiset.map_map, Function.comp_def] using this

/-- **5. It is enough to say the sentence of my family, whatever yours is, and of yours, whatever mine is.** What is read of the two together then
goes by the pairs of their two numbers and by nothing more. Nothing is supposed to add, and what is read may be of any kind. -/
theorem from_each_alone [Fintype V₀] (R : Family (V₀ × V₁) → X) (a : ∀ t, OnlyThrough fun s => R (together s t))
    (b : ∀ s, OnlyThrough fun t => R (together s t)) (s s' : Family V₀) (t t' : Family V₁)
    (e : ∀ k l, number s k * number t l = number s' k * number t' l) : R (together s t) = R (together s' t') := by
  have gone : ∀ (s : Family V₀) (t : Family V₁), (∀ k l, number s k * number t l = 0) → R (together s t) = R 0 := by
    intro s t z
    by_cases h : number s = 0
    · have := a t s 0 (h.trans number_zero.symm); simp only [none] at this; exact this
    · obtain ⟨k, hk⟩ := Function.ne_iff.1 h
      have : number t = 0 := funext fun l => (mul_eq_zero.1 (z k l)).resolve_left hk
      have := b s t 0 (this.trans number_zero.symm); simp only [none'] at this; exact this
  by_cases z : ∀ k l, number s k * number t l = 0
  · rw [gone s t z, gone s' t' fun k l => (e k l).symm.trans (z k l)]
  push Not at z
  obtain ⟨k₀, l₀, h⟩ := z
  have h' := h; rw [e] at h'
  have v := right_ne_zero_of_mul h; have v' := right_ne_zero_of_mul h'
  obtain ⟨g, p, q, co, ep, eq⟩ : ∃ g p q : GaussianInt, IsCoprime p q ∧ number t l₀ = g * p ∧ number t' l₀ = g * q := by
    have g0 : EuclideanDomain.gcd (number t l₀) (number t' l₀) ≠ 0 := fun h => v (EuclideanDomain.gcd_eq_zero_iff.1 h).1
    obtain ⟨p, hp⟩ := EuclideanDomain.gcd_dvd_left (number t l₀) (number t' l₀)
    obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_right (number t l₀) (number t' l₀)
    refine ⟨_, p, q, ?_, hp, hq⟩
    have bz := EuclideanDomain.gcd_eq_gcd_ab (number t l₀) (number t' l₀)
    generalize EuclideanDomain.gcd (number t l₀) (number t' l₀) = g at *
    refine ⟨EuclideanDomain.gcdA (number t l₀) (number t' l₀), EuclideanDomain.gcdB (number t l₀) (number t' l₀), mul_left_cancel₀ g0 ?_⟩
    rw [mul_one]
    calc _ = (g * p) * EuclideanDomain.gcdA (number t l₀) (number t' l₀) + (g * q) * EuclideanDomain.gcdB (number t l₀) (number t' l₀) := by ring
      _ = g := by rw [← hp, ← hq]; exact bz.symm
  have g0 : g ≠ 0 := by rintro rfl; exact v (by rw [ep, zero_mul])
  have q0 : q ≠ 0 := by rintro rfl; exact v' (by rw [eq, mul_zero])
  have x : ∀ k, number s k * p = number s' k * q := fun k => mul_left_cancel₀ g0 (by have := e k l₀; rw [ep, eq] at this; linear_combination this)
  have d : ∀ k, ∃ w, number s k = q * w := fun k => co.symm.dvd_of_dvd_mul_right ⟨number s' k, by rw [x]; ring⟩
  choose w hw using d
  have hw' : ∀ k, number s' k = p * w k := fun k => mul_right_cancel₀ q0 (by rw [← x, hw]; ring)
  have w0 : w k₀ ≠ 0 := fun z => left_ne_zero_of_mul h (by rw [hw, z, mul_zero])
  have y : ∀ l, q * number t l = p * number t' l := fun l => mul_left_cancel₀ w0 (by have := e k₀ l; rw [hw, hw'] at this; linear_combination this)
  obtain ⟨cq, hcq⟩ := copies_of q; obtain ⟨cp, hcp⟩ := copies_of p; obtain ⟨m, hm⟩ := some_family w
  calc R (together s t) = R (together (copies cq m) t) := a t _ _ (funext fun k => by rw [number_copies, hcq, hm, hw])
    _ = R (together m (copies cq t)) := by rw [copies_pass]
    _ = R (together m (copies cp t')) := b m _ _ (funext fun l => by rw [number_copies, number_copies, hcq, hcp, y])
    _ = R (together (copies cp m) t') := by rw [copies_pass]
    _ = R (together s' t') := a t' _ _ (funext fun k => by rw [number_copies, hcp, hm, hw'])

/-- **6. A chance is read so, and does not add.** So asking that what is read adds, as this seat did at 14:09, left chances out. -/
theorem a_chance_is_read_so : let R : Family (Unit × Unit) → ℤ := fun P => (number P ((), ())).norm
    OnlyThrough R ∧ ¬ ∀ P Q, R (P + Q) = R P + R Q := by
  intro R
  refine ⟨fun s s' e => by show Zsqrtd.norm _ = Zsqrtd.norm _; rw [e], fun h => ?_⟩
  have := h {(((), ()), rest)} {(((), ()), rest)}
  revert this; show ¬ Zsqrtd.norm _ = Zsqrtd.norm _ + Zsqrtd.norm _
  rw [number_add]; simp only [Pi.add_apply, number_one]; decide

/-- **7. For sums of pairs the sentence is to be said of the family of pairs.** Said of each of the two alone it settles single pairs, and leaves a
reader that tells a sum of pairs from a single pair of the same number. -/
theorem each_alone_is_not_enough_for_sums : ∃ R : Family (Bool × Bool) → Prop, (∀ t, OnlyThrough fun s => R (together s t)) ∧
    (∀ s, OnlyThrough fun t => R (together s t)) ∧ ¬ OnlyThrough R := by
  refine ⟨fun P => ∃ (s : Family Bool) (t : Family Bool), P = together s t, fun t s s' _ => propext ⟨fun _ => ⟨_, _, rfl⟩, fun _ => ⟨_, _, rfl⟩⟩,
    fun s t t' _ => propext ⟨fun _ => ⟨_, _, rfl⟩, fun _ => ⟨_, _, rfl⟩⟩, fun h => ?_⟩
  let P : Family (Bool × Bool) := {((false, false), rest)} + {((false, false), reverse rest)} + {((true, true), rest)}
  have e : number P = number (together ({(true, rest)} : Family Bool) ({(true, rest)} : Family Bool)) := by
    rw [one_with]; funext i; simp only [P, number_add, Pi.add_apply, Multiset.map_singleton, number_one]; revert i; decide
  have q : (∃ (s : Family Bool) (t : Family Bool), P = together s t) =
    ∃ (s : Family Bool) (t : Family Bool), together ({(true, rest)} : Family Bool) ({(true, rest)} : Family Bool) = together s t := h _ _ e
  obtain ⟨s, t, hst⟩ := q.mpr ⟨_, _, rfl⟩
  have mem : ∀ m, m ∈ P ↔ ∃ a ∈ s, ∃ b ∈ t, ((a.1, b.1), on a.2 b.2) = m := fun m => by
    rw [hst, together, Multiset.mem_map]
    exact ⟨fun ⟨p, h, e⟩ => ⟨p.1, (Multiset.mem_product.1 h).1, p.2, (Multiset.mem_product.1 h).2, e⟩,
      fun ⟨a, ha, b, hb, e⟩ => ⟨(a, b), Multiset.mem_product.2 ⟨ha, hb⟩, e⟩⟩
  obtain ⟨a, ha, _, _, e₁⟩ := (mem ((false, false), rest)).1 (by decide)
  obtain ⟨_, _, b, hb, e₂⟩ := (mem ((true, true), rest)).1 (by decide)
  have bad := (mem ((a.1, b.1), on a.2 b.2)).2 ⟨a, ha, b, hb, rfl⟩
  have a1 : a.1 = false := congrArg (fun m => m.1.1) e₁
  have b1 : b.1 = true := congrArg (fun m => m.1.2) e₂
  rw [a1, b1] at bad
  revert bad; generalize on a.2 b.2 = q; revert q; decide

/-- **8. Void's run.** With R and I the two signed counts of a family, Void 039's formula for the one answer is a reading of the pair of their two
numbers: the first part of (1 + i) times the product. -/
theorem voids_answer (u v : GaussianInt) : u.re * (v.re - v.im) - u.im * (v.re + v.im) = ((⟨1, 1⟩ : GaussianInt) * (u * v)).re := by
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]; ring

/-- **9.** And the same answer with the first family one step on is the other part. So two trials give the whole pair, u times v. -/
theorem two_trials_give_the_pair (u v u' v' : GaussianInt) (J : GaussianInt → GaussianInt → ℤ)
    (h : ∀ u v, J u v = u.re * (v.re - v.im) - u.im * (v.re + v.im)) :
    (J u v = J u' v' ∧ J (I * u) v = J (I * u') v') ↔ u * v = u' * v' := by
  have r : ∀ u : GaussianInt, (I * u).re = -u.im ∧ (I * u).im = u.re := fun u => by
    constructor <;> simp [I, Zsqrtd.re_mul, Zsqrtd.im_mul]
  simp only [h, (r _).1, (r _).2, Zsqrtd.ext_iff, Zsqrtd.re_mul, Zsqrtd.im_mul]
  constructor
  · rintro ⟨a, b⟩; constructor <;> linarith
  · rintro ⟨a, b⟩; constructor <;> linarith

end APFSib.Nowhere
