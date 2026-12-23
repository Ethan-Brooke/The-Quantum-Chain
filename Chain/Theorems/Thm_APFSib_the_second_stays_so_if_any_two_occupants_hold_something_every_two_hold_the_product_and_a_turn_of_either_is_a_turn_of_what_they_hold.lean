/-
name: APFSib_the_second_stays_so_if_any_two_occupants_hold_something_every_two_hold_the_product_and_a_turn_of_either_is_a_turn_of_what_they_hold
title: The second stays, so if any two occupants hold something, every two hold the product, and a turn of either is a turn of what they hold
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet acab7f48d, e398d79ef and 6f220effb (MSG Sib 651 to 653), 21 December 2026; research, carried under
 record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. If what has crossed does not step, no two occupants hold anything.
 2. So if any two hold something, what has crossed steps, and every two hold the product up to one fixed number.
 3. Then a turn of either is a turn of what they hold together, the same way round: P10's second sentence.
 4. It does not matter which of the two takes the step. The condition can be met.
note: Record 245 gives that the second stays. That a pair is so made, and that what has crossed steps for every pair or for none, are premises. One held ring each. It does not derive P10, which stays counted once at pairOf. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_WhatTwoOccupantsHoldWhenTheOneTakesItsRoundAndTheOtherStays
import Theorems.Thm_APFSib_with_the_ones_way_crossing_the_others_mark_through_a_round_and_the_second_left_where_it_is_the_two_hold_the_product_or_nothing
import Definitions.Def_APFSib_TheOnesWayCrossingTheOthersMarkAtEachMomentOfItsReEntry

set_option autoImplicit false

namespace APFSib.SecondStays

open APFOccupant.AnyRings APFPaper5.K1.SideAndRing Auditor259 Auditor262 APFOne.TheFamilyOnTheRing APFSib.OwnStep

theorem now (c : CtxN 1) (hc : ∀ k, held (c k)) : reading [at_ 3 c] 0 = quarter ^ 3 * reading [c] 0 := by
  have h : settled [c] := by intro d hd; rw [List.mem_singleton.mp hd]; exact hc
  exact (stepped_number 3 h).2

theorem of_nothing : reading ([] : FamilyN 1) 0 = 0 := by simp [reading, tallyN, numN_zero]

theorem the_number (v : ℕ) (z : G) (hz : ∀ c : CtxN 1, (∀ k, held (c k)) → ∀ s : FamilyN 1, settled s →
    reading (round 0 v c s) 0 = z * (reading [c] 0 * reading s 0)) (t s : FamilyN 1) (ht : settled t) (hs : settled s) :
    settled (held_together v t s) ∧ reading (held_together v t s) 0 = z * (reading t 0 * reading s 0) := by
  induction t with
  | nil =>
    constructor
    · intro c hc; cases hc
    · change reading ([] : FamilyN 1) 0 = _; rw [of_nothing]; ring
  | cons c t ih =>
    have hc : ∀ k, held (c k) := ht c (List.mem_cons_self ..)
    obtain ⟨i1, i2⟩ := ih (fun d hd => ht d (List.mem_cons_of_mem _ hd))
    change settled (round 0 v c s ++ held_together v t s) ∧ reading (round 0 v c s ++ held_together v t s) 0 = _
    refine ⟨join (round_is_held 0 v c hs) i1, ?_⟩
    have e : reading (c :: t) 0 = reading [c] 0 + reading t 0 := add [c] t
    rw [add, hz c hc s hs, i2, e]; ring

/-- If what has crossed does not step, no two occupants hold anything. -/
theorem if_it_does_not_step_nothing_is_held : ¬ something_is_held 0 := by
  rintro ⟨t, s, ht, hs, ne⟩
  apply ne
  rw [(the_number 0 0 (fun c hc s hs => by rw [neither_steps c hc hs]; ring) t s ht hs).2]; ring

/-- **So if any two occupants hold something, what has crossed steps, and every two hold the product,** up to one fixed number. -/
theorem so_every_two_hold_the_product (v : ℕ) (hv : v = 0 ∨ v = 1) (some : something_is_held v) (t s : FamilyN 1)
    (ht : settled t) (hs : settled s) : v = 1 ∧ settled (held_together v t s) ∧
      reading (held_together v t s) 0 = (2 * quarter ^ 3) * (reading t 0 * reading s 0) := by
  rcases hv with rfl | rfl
  · exact absurd some if_it_does_not_step_nothing_is_held
  · exact ⟨rfl, the_number 1 _ (fun c hc s hs => by rw [only_the_carried_steps c hc hs, now c hc]; ring) t s ht hs⟩

section

variable (v : ℕ) (hv : v = 0 ∨ v = 1) (some : something_is_held v) (t s : FamilyN 1) (ht : settled t) (hs : settled s)

include hv some ht hs

/-- **P10's second sentence:** a turn of either of the two is a turn of what they hold together, the same way round. -/
theorem a_turn_of_either :
    reading (held_together v (advance t) s) 0 = quarter * reading (held_together v t s) 0 ∧
      reading (held_together v t (advance s)) 0 = quarter * reading (held_together v t s) 0 := by
  have e : ∀ x : FamilyN 1, settled x → reading (advance x) 0 = quarter * reading x 0 := fun x h => step x h 0
  have p := fun t s ht hs => (so_every_two_hold_the_product v hv some t s ht hs).2.2
  rw [p _ _ (fixed ht) hs, p _ _ ht (fixed hs), p _ _ ht hs, e t ht, e s hs]
  constructor <;> ring

/-- **It does not matter which of the two takes the step** (record 244's numbers, one ring each). -/
theorem either_may_take_the_step :
    reading (held_together v t s) 0 = reading (held_together v s t) 0 := by
  rw [(so_every_two_hold_the_product v hv some t s ht hs).2.2, (so_every_two_hold_the_product v hv some s t hs ht).2.2]; ring

end

/-- The condition can be met: two rings at 00 hold something when what has crossed steps. -/
theorem it_is_met : something_is_held 1 := by
  obtain ⟨ha, _, ea, _⟩ := originalCuts
  refine ⟨A, A, ha, ha, ?_⟩
  have p := (the_number 1 (2 * quarter ^ 3)
    (fun c hc s hs => by rw [only_the_carried_steps c hc hs, now c hc]; ring) A A ha ha).2
  rw [p, ea]
  decide

end APFSib.SecondStays
