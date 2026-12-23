/-
name: APFSEO_After_a_paid_service_one_free_wire_brings_the_two_rings_on_together_and_another_turns_the_second_back_with_the_same_crossings_the_same_whole_bill_and_the_task_kept
title: After a paid service one free wire brings the two rings on together and another turns the second back, with the same crossings, the same whole bill and the task kept
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Can re-entry distinguish an occupant's own motion from intervention?" (Closet apf-seo/mobius-own-motion-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. mixed_bits, mixed_crosses, indistinguishable_drives, mixed_reenters: a step that moves the first ring on and the second back; no drive tells it from the common turn.
 2. mixed_relative, mixed_tie: the relative marks go over, and the agreement of the drives does not.
 3. timed_bank, timed_result, timed_paid, both_at_named: both wires on both original launches.
note: On the original serving trial. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheStepThatTakesOneRingOnAndTheOtherBackAndTheTwoTimedWires
import Theorems.Thm_APFSEO_Any_two_lists_of_waiting_times_are_run_on_the_two_rings_of_the_original_pair_by_one_fixed_wire_each_ring_as_it_would_go_alone
import Definitions.Def_APFSEO_AWireForEachListOfWaitingTimesOnEachOfTwoRings

set_option autoImplicit false

namespace OwnMotion

open LawsOfForm APFPaper1.Continuation APFOne

open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf knockSecondWire)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Domain089 (context89 afterService89 serveThenSettle89)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open APFPaper5.K1.SideAndRing (held)

open APFOne.TurnWriter

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Pair083 (named83)

open Seeker.Price086 (bill86)

open Seeker.Knock132 Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Meet317

open APFBuilder.OccupantRebuilt (ringsOf ofMarks)

open RawRotation (PairState)

open WireCheck (tracks raw raw_out)

open ReentryStudy

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

open ServedStudy RawRotation

open APFPaper5.K1.SideAndRing (knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open APFSib.Basement (ReEnters)

theorem mixed_bits (o : PairState) (i : Fin 2) (b : Bool) :
    mixed o (i,b) = if i = 0 then advance o (i,b) else !(advance o (i,b)) := by
  fin_cases i <;> cases b <;>
    simp [mixed,advance,RingExperiment.turn,APFSib.HeldRingWorld.Hold.act,
      APFSib.MobiusOccupant.ContextHoldReach.mono,APFSib.MobiusOccupant.ContextHoldReach.cknock]

theorem mixed_crosses (o : PairState) (i : Fin 2) : driveAt i (mixed o) = !driveAt i o := by
  rw [← flip_drive i o]
  unfold driveAt
  rw [mixed_bits,mixed_bits]
  split <;> simp

theorem indistinguishable_drives (o : PairState) (n : ℕ) (i : Fin 2) :
    driveAt i (mixed^[n] o) = driveAt i (advance^[n] o) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply' advance,
      mixed_crosses,flip_drive,ih]

theorem mixed_reenters (o : PairState) (i : Fin 2) :
    ReEnters (fun n => driveAt i (mixed^[n] o)) := by
  have e : (fun n => driveAt i (mixed^[n] o)) = (fun n => driveAt i (advance^[n] o)) :=
    funext fun n => indistinguishable_drives o n i
  rw [e]
  exact driver_reenters i o

theorem mixed_relative (o : PairState) (p : Fin 1 × Bool) :
    relative (mixed o) p = !(relative o p) := by
  have e (x : PairState) : relative (advance x) = relative x := co_rotate x 1
  rw [mixed,e,turn_relative,turn_relative]
  exact APFBuilder.K1OnHeldRings.two_common_knocks_turn_every_output_over _ p

theorem mixed_tie (o : PairState) : tied (mixed o) = tied o := by
  rw [mixed,tie_fixed,intervention_changes_tie,intervention_changes_tie,Bool.not_not]

theorem timed_bank (z : Memory) (h : lit z = true) (back : Bool) :
    bank (runWire WireCheck.G.dims (trialWire back) z) 0 = follow (bank z 0) straight ∧
    bank (runWire WireCheck.G.dims (trialWire back) z) 1 = follow (bank z 1) (times back) := by
  unfold trialWire
  rw [guarded_reads _ _ h,guarded_reads _ _ h]
  exact both_read z _ _

theorem timed_result (z : Memory) (h : lit z = true) (a : held (bank z 0))
    (b : held (bank z 1)) (back : Bool) :
    tracks (runWire WireCheck.G.dims (trialWire back) z) (effect back (raw z)) := by
  let y := runWire WireCheck.G.dims (trialWire back) z
  obtain ⟨l,r⟩ := timed_bank z h back
  have ready {u : APFPaper5.K1.SideAndRing.St} (hu : held u) : held (knock u) :=
    (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter u hu).1
  have hy : held (bank y 0) := by
    rw [show bank y 0 = _ from l,(matched_forward _ a).2]
    exact ready a
  have hz : held (bank y 1) := by
    rw [show bank y 1 = _ from r]
    cases back
    · exact (matched_forward _ b).2.symm ▸ ready b
    · exact (matched_reverse _ b).2.symm ▸ ready (ready (ready b))
  have eq : raw y = effect back (raw z) := by
    obtain ⟨l3,l7,_,_⟩ := opposite_readings _ a
    obtain ⟨r3,r7,t3,t7⟩ := opposite_readings _ b
    funext ⟨i,k⟩
    rw [raw_bank]
    unfold y
    fin_cases i <;> cases k <;> cases back <;>
      simp [effect,mixed_bits,advance,APFSib.MobiusOccupant.ContextHoldReach.cknock,
        l,r,times,raw_bank,l3,l7,r3,r7,t3,t7]
  rw [← eq]
  exact held_tracks y hy hz

theorem timed_paid (p : paid C hr x w s) (back : Bool) : Timed C hr x s w back := by
  have t := timed_result s.2 (paid_lit p) (p.2.2.1.2.2 0) (p.2.2.1.2.2 1) back
  exact ⟨⟨_,⟨trivial,rfl⟩,rfl⟩,empty_alone (parallelRead straight (times back)),
    retain_paid p (parallelRead straight (times back)) _ t,raw_out _ _ t⟩

theorem both_at_named (C : NNReal) (hc : 1 ≤ C) (b back : Bool) :
    Timed C (Seeker.Prediction312.respects hc) (start site b named83) (afterService89 named83) serveThenSettle89 back :=
  timed_paid (named_start C hc b) back

end OwnMotion
