/-
name: APFAuditor_the_old_family_and_both_orders_of_two_members_runs_on_it_are_whole_paid_experiments_and_each_member_acts_by_one_run_at_every_index_of_the_other
title: The old family, and both orders of two members' runs on it, are whole paid experiments, and each member acts by one run at every index of the other
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 290, Closet 8be95ca07, auditor/290/check, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems, and a definition's "private" is dropped for that. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 For any list of members as in Sib's row 4271, at one finite width with full capacity.
 1. swapAt: the two members' runs may be done in either order, on whatever the context holds.
 2. reached: the family's launch, from the seat, holds just what its members hold.
 3. run: any list of holds, then the drawing of all it leaves marked, is one allowed run from the seat, with a bill of one eps a record.
 4. families: the old family closed by its drawing, whose bill is the sum of its members' own; and the family, then either member's run, then the other's,
    then any test, then the drawing: each is one whole paid experiment from the seat.
note: The Auditor: the old closing and the two extensions are alternative experiments, and the members act before the last drawing. A family whose rows run different programs is not one uniform step of a member. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Definitions.Def_APFAuditor_AMembersRunPutAtTheContextsWidthTheLaunchOfAFamilyAndAWholePaidRunFromTheSeat
import Theorems.Thm_APFSib_K4_on_the_rebuilt_occupant_its_four_clauses_together_for_two_members_of_one_context_of_held_rings_read_against_ring_0

set_option autoImplicit false

namespace APFAuditor.Family290

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun

open scoped Kronecker ComplexOrder

open APFSib.K4OnTheOccupant

variable {m n g : ℕ}

theorem swapAt (h : m * n = g) (w : List (RMove m)) (v : List (RMove n)) (q : Outs g) :
    doneTo (putAt h (holdsOf (firstRun n w))) (doneTo (putAt h (holdsOf (secondRun m v))) q) =
    doneTo (putAt h (holdsOf (secondRun m v))) (doneTo (putAt h (holdsOf (firstRun n w))) q) := by
  subst g
  exact (the_members_runs_on_a_pair w v).2 q

theorem reached (L : Members n) :
    doneTo (launch L) (fun _ => true) = finish L := by
  rw [launch, doneTo_append]
  change doneTo (allRuns L) ((fromSeat (start L)).act (fun _ => true)) = _
  rw [every_reading_is_reached_from_the_seat, the_members_run_side_by_side]

variable (M : Made) (e : NNReal) (C : ℕ → NNReal)

variable (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)

include hC

theorem run (l : List (Hold g)) (r : Outs g) (hr : doneTo l (fun _ => true) = r) :
    paidRun M e C l (marked r) := by
  have ex := the_completed_run M e C hC l (seatM M g) rfl
  dsimp only at ex
  rw [show readAgainst (M.outs g (seatM M g).1) = fun _ => true from funext (seatM_reads M g), hr] at ex
  refine ⟨ex.1, ex.2.1, ?_, ex.2.2⟩
  unfold resource
  rw [kept_is_drawn, testWord_draws]

/-- The old family and both extensions are alternative complete experiments.
    The two members act before the closing drawing, after all original rows. -/
theorem families (L : Members n) (w : List (RMove L.length)) (v : List (RMove n))
    (t : List (Hold (rings n L.length))) :
    let h : L.length * n = rings n L.length := (rings_eq L.length).symm
    let A := putAt h (holdsOf (firstRun n w))
    let B := putAt h (holdsOf (secondRun L.length v))
    let D := marked (doneTo t (doneTo B (doneTo A (finish L))))
    paidRun M e C (launch L) (marked (finish L)) ∧
    calibration e (rings n L.length) (resource (rings n L.length)
      ⟨_, testWord (launch L) (marked (finish L))⟩) =
      e * ((L.map fun b => (marked (doneTo b.1 b.2)).card).sum : ℕ) ∧
    paidRun M e C (launch L ++ A ++ B ++ t) D ∧
    paidRun M e C (launch L ++ B ++ A ++ t) D := by
  intro h A B D
  have old := run M e C hC (launch L) (finish L) (reached L)
  refine ⟨old, ?_, run M e C hC _ _ ?_, run M e C hC _ _ ?_⟩
  · rw [old.2.2.2, marked_finish]
  · rw [doneTo_append, doneTo_append, doneTo_append, reached]
  · rw [doneTo_append, doneTo_append, doneTo_append, reached]
    exact congrArg (doneTo t) (swapAt h w v (finish L))

end APFAuditor.Family290
