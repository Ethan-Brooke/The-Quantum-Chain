/-
name: APFAuditor_with_pairs_read_as_carried_across_the_others_own_held_ring_changing_the_two_over_changes_only_ring_names_and_a_turn_of_either_is_a_turn_of_the_joint
title: With "pairs" read as carried across the other's own held ring, changing the two over changes only ring names, and a turn of either is a turn of the joint
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 259 and 260, Closet branch auditor/260-b91513ac, 21 December 2026; private research, carried under
 record 196. Definitions are placed apart from theorems and imports pointed at the rows. No statement is changed.
status: PROVED (standard axioms), with record 243 as the reading of "pairs".
statement: in words.
 1. Restricting to one ring keeps every ordered output with its multiplicity, so the ring's number is the occupant's own.
 2. What the two hold together is the product of their numbers, ring by ring.
 3. With the two changed over, the numbers are the same and only the ring names change over (record 244), on any sum.
 4. A turn of either is a turn of what they hold together, the same way round: P10's second sentence.
note: Neither the exchange nor the shared turn is a premise. No link is supplied. What carries it is record 243, in answer. No physical contact, delivery or supply of a sum is shown.
No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFAuditor_WhatTheOneHoldsCarriedAcrossTheOthersOwnHeldRing

set_option autoImplicit false

namespace Auditor259

open APFOccupant.AnyRings APFPaper5.K1.SideAndRing

variable {n m : ℕ}

theorem original (s : FamilyN n) (k : Fin n) :
    (atRing s k).map (fun c => c 0) = s.map (fun c => c k) := by
  simp [atRing,Function.comp_def]

theorem staysHeld (s : FamilyN n) (h : settled s) (k : Fin n) :
    settled (atRing s k) := by
  intro c hc j
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  exact h d hd k

/-- No matching assumption between two tallies. Count the same ordered
    outputs at cells 3 and 7 directly, including repetitions. -/
theorem sameCounts (s : FamilyN n) (k : Fin n) (x y : Bool) :
    tallyN (atRing s k) (0,x,y) = tallyN s (k,x,y) := by
  induction s with
  | nil => rfl
  | cons c s ih =>
    change tallyN ((fun _ => c k) :: atRing s k) _ = _
    rw [tallyN_cons,tallyN_cons,Pi.add_apply,Pi.add_apply,ih]
    rfl

theorem ownNumber (s : FamilyN n) (k : Fin n) :
    reading (atRing s k) 0 = reading s k := by
  unfold reading numN
  apply Finset.sum_congr rfl
  rintro ⟨x,y⟩ _
  rw [sameCounts]

theorem ownKnock (s : FamilyN n) (k : Fin n) :
    atRing (s.map knockCtx) k = (atRing s k).map knockCtx := by
  simp only [atRing,List.map_map]
  rfl

theorem step (s : FamilyN n) (h : settled s) (k : Fin n) :
    reading (s.map knockCtx) k = quarter * reading s k := by
  unfold reading
  rw [a_family_of_held_rings_knocked_holds_its_tally_knocked s h,
      a_knocked_tallys_number_is_i_times]
  rfl

theorem value (s : FamilyN n) (t : FamilyN m) (k : Fin n) (j : Fin m) :
    answer s t k j = reading s k * reading t j := by
  unfold answer across
  rw [ownNumber]

theorem changedOver (s : FamilyN n) (t : FamilyN m) (k : Fin n) (j : Fin m) :
    answer s t k j = answer t s j k := by
  rw [value,value,mul_comm]

theorem allSums (xs : List (FamilyN n × FamilyN m)) (k : Fin n) (j : Fin m) :
    whole xs k j = whole (xs.map Prod.swap) j k := by
  unfold whole
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨s,t⟩ _
  exact changedOver s t k j

/-- Both operands actually undergo the ring update in the respective
    alternatives. No shared-turn law for the joint is supplied. -/
theorem common (s : FamilyN n) (t : FamilyN m) (hs : settled s) (ht : settled t)
    (k : Fin n) (j : Fin m) :
    answer (s.map knockCtx) t k j = quarter * answer s t k j ∧
    answer s (t.map knockCtx) k j = quarter * answer s t k j := by
  simp only [value,step s hs,step t ht]
  constructor <;> ring

/-- One rest, its actual knock, and the three distinct assignments.
    The same two heading indices are used at every summand.
    At general s some values can coincide. -/
theorem distinctThree (s : FamilyN n) (k j : Fin n) :
    let b := s.map knockCtx
    whole [(s,s),(b,b),(s,b)] k j = whole [(s,s),(b,b),(b,s)] j k :=
  allSums [(s,s),(s.map knockCtx,s.map knockCtx),(s,s.map knockCtx)] k j

end Auditor259
