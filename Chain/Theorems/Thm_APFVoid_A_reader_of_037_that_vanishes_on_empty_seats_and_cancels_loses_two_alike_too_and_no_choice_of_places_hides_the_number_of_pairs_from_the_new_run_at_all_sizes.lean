/-
name: APFVoid_A_reader_of_037_that_vanishes_on_empty_seats_and_cancels_loses_two_alike_too_and_no_choice_of_places_hides_the_number_of_pairs_from_the_new_run_at_all_sizes
title: A reader of 037 that vanishes on empty seats and cancels loses two alike too, and no choice of places hides the number of pairs from the new run at all sizes
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 039, two families and one measured answer on 096 (Closet void/two-families-096), 23 December 2026, 14:34. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 unchanged, unbounded, sameRawDifferentMembers: the old reader, the places, and equal rooms for different members.
note: The contact is supplied, and so is the list of encounters. That the ring it draws belongs to both is not shown. P10 is not derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFVoid_On_one_original_launch_the_answer_for_two_families_adds_in_each_cancels_in_each_passes_both_comparisons_and_leaves_nothing_of_either_member_alone

set_option autoImplicit false

noncomputable section

namespace Astra.JointLimits096

open APFPaper1.Continuation APFOne

open JointReading096 (Family grid finalRoom J score)

open TwoInputs096 (Phase)

open Seeker.Dispatch (Room)

open RailReference096 (ending)

/-- An additive decoder of 037 alone that is zero on two vacancies and
    cancels a reverse on the right loses its positive-positive value too. -/
theorem unchanged {G : Type} [AddCommGroup G] (f : Room → G)
    (empty : f (ending [(1,1)])=0)
    (cancel : f (ending [(2,2)]) + f (ending [(2,0)])=0) :
    f (ending [(2,2)])=0 := by
  have eq : ending [(2,0)]=ending [(1,1)] := by
    unfold ending; rfl
  rwa [eq,empty,add_zero] at cancel

private theorem size (a b : Family) (n m : ℕ) :
    a.length*b.length ≤ (grid n m a b).length := by
  have padLength (l : Family) (k : ℕ) : l.length ≤ (JointReading096.pad k l).length := by
    simp [JointReading096.pad]
  have area (l : List (Option Phase)) :
      (l.flatMap fun x => (JointReading096.pad m b).map (JointReading096.encounter x)).length =
      l.length*(JointReading096.pad m b).length := by
    induction l with
    | nil => simp
    | cons x xs ih => simp [ih,Nat.add_mul,Nat.add_comm]
  rw [grid,area]
  exact Nat.mul_le_mul (padLength _ _) (padLength _ _)

/-- Arbitrary finite padding, even if chosen separately for every question,
    cannot make this one-slot-per-pair instrument forget width on all sizes. -/
theorem unbounded (C : NNReal) (ok : 4≤cap C gTwo) (N M : Family → Family → ℕ) :
    ∃ a b : Family,
      J C (N a b) (M a b) a b=J C (N [] []) (M [] []) [] [] ∧
      finalRoom (grid (N a b) (M a b) a b) ≠ finalRoom (grid (N [] []) (M [] []) [] []) := by
  let r := grid (N [] []) (M [] []) [] []
  let b : Family := List.replicate (r.length+1) 0
  refine ⟨[0,2],b,?_,?_⟩
  · exact (TwoFamilies096.cancelLeft C ok (N [0,2] b) (M [0,2] b) 0 b).trans
      (by rw [JointReading096.pairs C ok]; rfl)
  · intro h
    have w := ((JointReading096.erased C ok _ _).mp h).1
    have big := size [0,2] b (N [0,2] b) (M [0,2] b)
    rw [w] at big
    change 2 * b.length ≤ r.length at big
    rw [show b.length = r.length+1 by simp [b]] at big
    omega

theorem sameRawDifferentMembers (C : NNReal) (ok : 4≤cap C gTwo) :
    finalRoom (grid 2 2 [0,2] [0,0])=finalRoom (grid 2 2 [] []) ∧
    finalRoom (grid 2 2 [0,0] [0,2])=finalRoom (grid 2 2 [] []) ∧
    finalRoom (grid 2 2 [1] [0])=finalRoom (grid 2 2 [0] [1]) ∧
    finalRoom (grid 2 2 [1] [0])≠finalRoom (grid 2 2 [0] [0]) := by
  have raw (a b d e : Family) (ha : a.length≤2) (hb : b.length≤2)
      (hd : d.length≤2) (he : e.length≤2) :
      finalRoom (grid 2 2 a b) = finalRoom (grid 2 2 d e) ↔ score a b=score d e := by
    rw [JointReading096.raw C ok _ _ _ _ _ _ ha hb hd he,JointReading096.pairs C ok,
        JointReading096.pairs C ok]
  refine ⟨?_,?_,?_,?_⟩
  all_goals try unfold Ne
  all_goals rw [raw _ _ _ _ (by decide) (by decide) (by decide) (by decide)]
  all_goals decide +kernel

end Astra.JointLimits096
