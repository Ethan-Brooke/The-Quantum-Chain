/-
name: APFBuilder_two_rings_by_themselves_hold_a_value_that_their_two_steps_turn_opposite_ways_round_and_a_third_ring_gives_the_same_way_round_beside_it_and_does_not_choose
title: Two rings by themselves hold a value that their two steps turn opposite ways round, and a third ring gives the same way round beside it and does not choose
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, session EthanBrooke-01WrrBvu, 21 December 2026 (MSG builder 610), after Auditor 275; research, carried under
 record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Read against each other, two rings give the one's number times the other's mirrored, up to one fixed number.
 2. In the rebuilt context of two rings, take that value off the physical objects. The step of the one ring turns it a quarter, the
    step of the other turns it a quarter back, the common knock leaves it alone, and it is never nought.
 3. In a context of three rings, two rings read against the third hold a value that both steps turn the same way (row 4041). Beside it
    they hold one that their steps turn opposite ways. The common knock leaves both alone. So a third ring makes room for the same way
    round, and does not choose it.
note: The two members are two rings of one context, as in row 4041. P10's same way round is not derived, and P10 stays counted once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBuilder_WhatTwoRingsHoldByThemselvesAndThePairWithTheSecondMirrored
import Theorems.Thm_APFBuilder_two_rings_read_against_a_third_hold_a_signed_value_that_either_rings_own_step_turns_the_one_quarter_and_with_no_third_ring_there_is_none_but_nought
import Definitions.Def_APFBuilder_WhatTwoRingsHoldTogetherReadAgainstAThirdOnThePhysicalObjects

set_option autoImplicit false

namespace APFBuilder.OccupantRebuilt

open APFPaper1.Continuation APFB06 APFPaper6.TurnRule3 APFPaper6.TwoWays APFAuditor.Home275

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1Finish

open APFSib.HeldRingWorld (Hold Rd)

section Ways

variable (m : Made) (eps : NNReal) (C : ℕ → NNReal) (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g)

theorem between_reads (x : m.X 1) (K : Finset (Rd 1)) :
    between m eps C hC (APFB01.physicalClass (CtM m eps C 1) (x, K)) = num (readAgainst (m.outs 1 x)) 0 := rfl

theorem crossed_reads (x : m.X 2) (K : Finset (Rd 2)) :
    crossed m eps C hC (APFB01.physicalClass (CtM m eps C 2) (x, K)) =
      pairOf (num (readAgainst (m.outs 2 x)) 0) (mirrored (num (readAgainst (m.outs 2 x)) 1)) := rfl

/-- **28. Read against each other, two rings give the one's number times the other's mirrored,** up to one fixed
number, `1 - i`. -/
theorem read_against_each_other_one_of_the_two_is_mirrored (o : Outs 2) :
    cmul 1 (-1) (num (readAgainst o) 0) = cmul (mirrored (num o 0)).r (mirrored (num o 0)).x (num o 1) := by
  have e : ∀ b, readAgainst o (0, b) = (if b then (against (o (0, false)) (o (0, true)) (o (1, false)) (o (1, true))).2
      else (against (o (0, false)) (o (0, true)) (o (1, false)) (o (1, true))).1) := fun _ => rfl
  simp only [num, e, mirrored]
  generalize o (0, false) = a
  generalize o (0, true) = b
  generalize o (1, false) = c
  generalize o (1, true) = d
  revert a b c d
  decide

theorem num_after_a_common_knock (o : Outs 2) : num (readAgainst (cknock o)) 0 = num (readAgainst o) 0 := by
  rw [(read_against_one_more_ring_the_common_knock_changes_nothing o).1]

/-- **29. Two rings by themselves turn it opposite ways round.** The step of the one turns what the two hold a quarter;
the step of the other turns it a quarter back; the common knock leaves it alone; and it is never nought. -/
theorem two_rings_by_themselves_turn_opposite_ways_round (x : m.X 1) (K K' : Finset (Rd 1)) :
    between m eps C hC (APFB01.physicalClass (CtM m eps C 1) (m.act 1 (oneKnock 1) x, K')) =
        quarter (between m eps C hC (APFB01.physicalClass (CtM m eps C 1) (x, K))) ∧
      quarter (between m eps C hC (APFB01.physicalClass (CtM m eps C 1) (m.act 1 (oneKnock 0) x, K'))) =
        between m eps C hC (APFB01.physicalClass (CtM m eps C 1) (x, K)) ∧
      between m eps C hC (APFB01.physicalClass (CtM m eps C 1) (m.act 1 (commonHold 2) x, K')) =
        between m eps C hC (APFB01.physicalClass (CtM m eps C 1) (x, K)) ∧
      between m eps C hC (APFB01.physicalClass (CtM m eps C 1) (x, K)) ≠ ⟨0, 0, 0, 0⟩ := by
  have first : ∀ o : Outs 2, num (readAgainst (one 1 o)) 0 = quarter (num (readAgainst o) 0) := by
    intro o
    have e : ∀ (o : Outs 2) b, readAgainst o (0, b) =
        (if b then (against (o (0, false)) (o (0, true)) (o (1, false)) (o (1, true))).2
          else (against (o (0, false)) (o (0, true)) (o (1, false)) (o (1, true))).1) := fun _ _ => rfl
    have a0 : ∀ b, one (1 : Fin 2) o (0, b) = o (0, b) := fun b => if_neg (show ¬ (0 : Fin 2) = 1 by decide)
    have a1 : one (1 : Fin 2) o (1, false) = !o (1, true) := by simp [one, cknock]
    have a2 : one (1 : Fin 2) o (1, true) = o (1, false) := by simp [one, cknock]
    simp only [num, e, a0, a1, a2]
    generalize o (0, false) = a
    generalize o (0, true) = b
    generalize o (1, false) = c
    generalize o (1, true) = d
    revert a b c d
    decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [between_reads, between_reads, m.acts, one_knock_is_one]; exact first _
  · rw [between_reads, between_reads, m.acts, one_knock_is_one, ← first, both]; exact num_after_a_common_knock _
  · rw [between_reads, between_reads, m.acts, the_common_hold_is_the_common_knock]; exact num_after_a_common_knock _
  · rw [between_reads]
    generalize readAgainst (m.outs 1 x) = v
    intro e
    have a := congrArg Num4.r e
    revert a
    simp only [num, z]
    generalize v (0, false) = p
    revert p; decide

/-- **30. A third ring does not choose the way round.** Read against it, two rings hold the value that both steps turn
the same way (22), and beside it one that their steps turn opposite ways, which the common knock leaves alone too. -/
theorem a_third_ring_does_not_choose_the_way_round (x : m.X 2) (K K' : Finset (Rd 2)) :
    crossed m eps C hC (APFB01.physicalClass (CtM m eps C 2) (m.act 2 (oneKnock 1) x, K')) =
        jquarter (crossed m eps C hC (APFB01.physicalClass (CtM m eps C 2) (x, K))) ∧
      jquarter (crossed m eps C hC (APFB01.physicalClass (CtM m eps C 2) (m.act 2 (oneKnock 2) x, K'))) =
        crossed m eps C hC (APFB01.physicalClass (CtM m eps C 2) (x, K)) ∧
      crossed m eps C hC (APFB01.physicalClass (CtM m eps C 2) (m.act 2 (commonHold 3) x, K')) =
        crossed m eps C hC (APFB01.physicalClass (CtM m eps C 2) (x, K)) ∧
      crossed m eps C hC (APFB01.physicalClass (CtM m eps C 2) (x, K)) ≠ nilJ := by
  have nz : ∀ b, z (!b) = -z b := by intro b; cases b <;> decide
  have c1 := commute (m.outs 2 x) 0
  have c2 := commute (m.outs 2 x) 1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [crossed_reads, crossed_reads, m.acts, one_knock_is_one]
    refine (congrArg (fun v : Outs 2 => pairOf (num v 0) (mirrored (num v 1))) c1).trans ?_
    simp [pairOf, num, mirrored, jquarter, quarter, cmul, one, cknock, nz]
    ring
  · rw [crossed_reads, crossed_reads, m.acts, one_knock_is_one]
    refine (congrArg (fun v : Outs 2 => jquarter (pairOf (num v 0) (mirrored (num v 1)))) c2).trans ?_
    simp [pairOf, num, mirrored, jquarter, quarter, cmul, one, cknock, nz]
    ring
  · rw [crossed_reads, crossed_reads, m.acts, the_common_hold_is_the_common_knock]
    rw [(read_against_one_more_ring_the_common_knock_changes_nothing (m.outs 2 x)).1]
  · rw [crossed_reads]
    generalize readAgainst (m.outs 2 x) = v
    intro e
    have a := congrArg (fun t : Joint2 => t.1.r) e
    have b := congrArg (fun t : Joint2 => t.1.x) e
    revert a b
    simp only [pairOf, num, mirrored, nilJ, z]
    generalize v (0, false) = p
    generalize v (0, true) = q
    generalize v (1, false) = p'
    generalize v (1, true) = q'
    revert p q p' q'
    decide

end Ways

end APFBuilder.OccupantRebuilt
