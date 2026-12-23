/-
name: APFSib_two_alike_at_one_place_hold_what_is_the_same_changed_over_or_the_reverse_and_no_third_so_of_four_numbers_they_hold_three_or_one_and_to_act_on_one_alone_tells_them_apart
title: Two alike at one place hold what is the same changed over, or the reverse, and no third, so of four numbers they hold three or one, and to act on one alone tells them apart
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the proposition in full, and two alike at one place, Closet 70ca4dd93 and 2584c4e32, 23 December 2026, on the author's words to him of 10:31, "i think we need to fully formalize our proposition first",
 and 10:40, "yes"; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 Let what two hold be the same when they are changed over, but for a common turn.
 1. two_kinds, one_sign_for_all: that turn is none or a half, and where sums may be held one sign serves for all.
 2. nothing_reads_across: no reading that treats the two alike joins the kinds.
 3. minus_holds_no_plain_pair, plus_holds_a_plain_pair_only_of_the_same, twice_or_never, three_and_one: which pairs and how many numbers are left.
 4. changed_over_only_names_change, a_step_keeps_the_kind, to_act_on_one_alone_tells_them_apart, both_kinds_can_be_drawn.
note: That two alike are the same changed over but for a common turn is asked, and is not ruled. Which kind the occupant is, is not said. So P10's four numbers are for two that something tells apart. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_WhatTwoWithTheSameWaysHoldAndTheTwoChangedOver
import Theorems.Thm_APFSib_the_proposition_if_each_ring_at_a_place_of_two_is_a_way_of_everything_there_a_step_of_either_is_one_act_and_what_is_read_is_the_sum_of_its_pairs_and_no_ring_is_left_out
import Definitions.Def_APFSib_APlaceOfAnyThingsWithHeldRingsAtTheirWaysAStepOfEachAndWhatIsRead

set_option autoImplicit false

namespace APFSib.TwoAlike

open APFSib.Proposition

variable {W : Type}

/-- **1. To change the two over is to change names, and no ring turns** (record 244). -/
theorem changed_over_only_names_change {Ring : Type} [Fintype Ring] [DecidableEq W] (P : Place (Fin 2) (fun _ => W) Ring)
    (x : Ring → Bool × Bool) : (changedOver P).reads x = over (P.reads x) := by
  funext i j
  unfold Place.reads over changedOver
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [if_true, if_neg (by decide : (1 : Fin 2) ≠ 0)]
  exact if_congr and_comm rfl rfl

/-- **2. There are two kinds, and no third.** Let the two changed over be the same, but for a common turn, which the place does not tell.
Then that turn is none or a half. -/
theorem two_kinds (N : Read W) (live : N ≠ 0) (q : Bool × Bool) (same : over N = fun i j => num q * N i j) :
    (over N = N) ∨ (over N = -N) := by
  obtain ⟨i, j, h⟩ : ∃ i j, N i j ≠ 0 := by
    by_contra c; exact live (funext fun i => funext fun j => not_not.1 fun h => c ⟨i, j, h⟩)
  have a : N j i = num q * N i j := congrFun (congrFun same i) j
  have b : N i j = num q * N j i := congrFun (congrFun same j) i
  have k : (num q * num q - 1) * N i j = 0 := by linear_combination -num q * a - b
  have s : num q * num q = 1 := by
    rcases mul_eq_zero.1 k with e | e
    · linear_combination e
    · exact absurd e h
  obtain ⟨u, v⟩ := q
  cases u <;> cases v
  · left; rw [same]; funext i j; simp [num]
  · exact absurd s (by decide)
  · exact absurd s (by decide)
  · right; rw [same]; funext i j; simp [num]

/-- **3. One kind for all that the two can hold.** If sums may be held, both signs may not: a sum of one of each is of neither kind. -/
theorem one_sign_for_all (N M : Read W) (n : over N = N) (m : over M = -M) (hN : N ≠ 0) (hM : M ≠ 0) :
    over (N + M) ≠ N + M ∧ over (N + M) ≠ -(N + M) := by
  have e : over (N + M) = N - M := by
    have : over (N + M) = over N + over M := rfl
    rw [this, n, m, sub_eq_add_neg]
  have two : ∀ z : GaussianInt, z + z = 0 → z = 0 := fun z h => by
    have : (2 : GaussianInt) * z = 0 := by linear_combination h
    exact (mul_eq_zero.1 this).resolve_left (by decide)
  constructor
  · intro h
    refine hM (funext fun i => funext fun j => two _ ?_)
    have this : N i j - M i j = N i j + M i j := congrFun (congrFun (e.symm.trans h) i) j
    linear_combination -this
  · intro h
    refine hN (funext fun i => funext fun j => two _ ?_)
    have this : N i j - M i j = -(N i j + M i j) := congrFun (congrFun (e.symm.trans h) i) j
    linear_combination this

/-- **4. Nothing that treats the two alike reads across the kinds.** So to hold of one kind only costs nothing that could be read. -/
theorem nothing_reads_across (K : Read W → Read W → GaussianInt) (alike : ∀ a b, K (over a) (over b) = K a b)
    (neg : ∀ a b, K a (-b) = -K a b) (N M : Read W) (n : over N = N) (m : over M = -M) : K N M = 0 := by
  have h := alike N M
  rw [n, m, neg] at h
  have : (2 : GaussianInt) * K N M = 0 := by linear_combination -h
  exact (mul_eq_zero.1 this).resolve_left (by decide)

/-- **5. The minus kind is never on one way together.** -/
theorem minus_is_never_on_one_way (N : Read W) (m : over N = -N) (i : W) : N i i = 0 := by
  have h : N i i = -N i i := congrFun (congrFun m i) i
  have : (2 : GaussianInt) * N i i = 0 := by linear_combination h
  exact (mul_eq_zero.1 this).resolve_left (by decide)

/-- **6. The minus kind never holds one plain pair.** -/
theorem minus_holds_no_plain_pair (x y : W → GaussianInt) (m : over (pair x y) = -pair x y) : pair x y = 0 := by
  funext i j
  have a : x i * y i = 0 := minus_is_never_on_one_way _ m i
  have b : x j * y j = 0 := minus_is_never_on_one_way _ m j
  have c : x j * y i = -(x i * y j) := congrFun (congrFun m i) j
  show x i * y j = 0
  rcases mul_eq_zero.1 a with h | h
  · rw [h, zero_mul]
  · have : x i * y j = 0 := by linear_combination c - x j * h
    exact this

/-- **7. The plus kind holds a plain pair only of two that hold the same,** but for a factor. -/
theorem plus_holds_a_plain_pair_only_of_the_same (x y : W → GaussianInt) : over (pair x y) = pair x y ↔ ∀ i j, x i * y j = x j * y i :=
  ⟨fun h i j => (congrFun (congrFun h i) j).symm, fun h => funext fun i => funext fun j => (h i j).symm⟩

/-- **8. Twice, or never.** Made alike, two on one way read twice the plain pair, or nought. In squares: four times it, where two that are
told apart give it once for each order, twice in all. So the plus kind comes together twice as strongly, and the minus kind not at all. -/
theorem twice_or_never (x y : W → GaussianInt) (i : W) :
    over (madeAlike 1 x y) = madeAlike 1 x y ∧ over (madeAlike (-1) x y) = -madeAlike (-1) x y ∧
    madeAlike 1 x y i i = 2 * (x i * y i) ∧ madeAlike (-1) x y i i = 0 ∧
    (madeAlike 1 x y i i).norm = 2 * ((x i * y i).norm + (x i * y i).norm) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext a b; simp only [over, madeAlike]; ring
  · funext a b; simp only [over, madeAlike, Pi.neg_apply]; ring
  · simp only [madeAlike]; ring
  · simp only [madeAlike]; ring
  · have : madeAlike 1 x y i i = 2 * (x i * y i) := by simp only [madeAlike]; ring
    rw [this, Zsqrtd.norm_mul]
    have : (2 : GaussianInt).norm = 4 := by decide
    rw [this]; ring

/-- **9. Of the four numbers of two ways each, three are of the one kind and one of the other.** -/
theorem three_and_one (N : Read (Fin 2)) :
    (over N = N ↔ N 1 0 = N 0 1) ∧ (over N = -N ↔ N 0 0 = 0 ∧ N 1 1 = 0 ∧ N 1 0 = -N 0 1) := by
  constructor
  · constructor
    · intro h; exact congrFun (congrFun h 0) 1
    · intro h; funext i j; fin_cases i <;> fin_cases j <;> simp [over, h]
  · constructor
    · intro h; exact ⟨minus_is_never_on_one_way N h 0, minus_is_never_on_one_way N h 1, congrFun (congrFun h 0) 1⟩
    · rintro ⟨a, b, c⟩; funext i j; fin_cases i <;> fin_cases j <;> simp [over, a, b, c]

/-- **10. A step keeps the kind.** -/
theorem a_step_keeps_the_kind (N : Read W) (c : GaussianInt) :
    (over N = N → over (fun i j => c * N i j) = fun i j => c * N i j) ∧ (over N = -N → over (fun i j => c * N i j) = -fun i j => c * N i j) := by
  constructor <;> intro h <;> funext i j
  · show c * N j i = c * N i j; rw [show N j i = N i j from congrFun (congrFun h i) j]
  · show c * N j i = -(c * N i j); rw [show N j i = -N i j from congrFun (congrFun h i) j]; ring

/-- **11. To act on one of them alone is to tell them apart.** Turn the first's second way alone a quarter, and what was of the minus kind
is of neither. -/
theorem to_act_on_one_alone_tells_them_apart :
    over opposed = -opposed ∧
    ∀ q : Bool × Bool, over (fun i j => (if i = 1 then I else 1) * opposed i j) ≠ fun i j => num q * ((if i = 1 then I else 1) * opposed i j) := by
  constructor
  · funext i j; fin_cases i <;> fin_cases j <;> decide
  · rintro ⟨u, v⟩ h
    have a := congrFun (congrFun h 0) 1
    have b := congrFun (congrFun h 1) 0
    revert a b
    cases u <;> cases v <;> decide

/-- **12. Both kinds are there to be had in rings:** two rings, one at each order, turned alike or half a turn apart. -/
theorem both_kinds_can_be_drawn : ∃ (P : Place (Fin 2) (fun _ => Fin 2) (Fin 2)) (x y : Fin 2 → Bool × Bool), P.EachRingIsAWayOfEverything ∧
    P.reads x ≠ 0 ∧ over (P.reads x) = P.reads x ∧ P.reads y ≠ 0 ∧ over (P.reads y) = -P.reads y := by
  let P : Place (Fin 2) (fun _ => Fin 2) (Fin 2) := ⟨fun r t => some (if t = 0 then r else 1 - r)⟩
  have hx : ∀ i j, P.reads (fun _ => (false, false)) i j = if i = j then 0 else 1 := by decide
  have hy : ∀ i j, P.reads (fun r => if r = 0 then (false, false) else (true, true)) i j = if i = j then 0 else if i = 0 then 1 else -1 := by decide
  refine ⟨P, fun _ => (false, false), fun r => if r = 0 then (false, false) else (true, true), fun r t => rfl, ?_, ?_, ?_, ?_⟩
  · intro h; have := (hx 0 1).symm.trans (congrFun (congrFun h 0) 1); exact absurd this (by decide)
  · funext i j; show P.reads _ j i = P.reads _ i j; rw [hx, hx]; simp [eq_comm]
  · intro h; have := (hy 0 1).symm.trans (congrFun (congrFun h 0) 1); exact absurd this (by decide)
  · funext i j; show P.reads _ j i = -P.reads _ i j; rw [hy, hy]; fin_cases i <;> fin_cases j <;> decide

end APFSib.TwoAlike
