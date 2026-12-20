/-
APF Foundation Ledger — private research, Seeker 311
name: APFSeeker_TheReadingOfAPaidQuestionFromARepresentedTwoRingTally
title: A partial word is tested against the current room and the entire spent prefix
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, compact 097, 222–233, 307, Sib 618, master 35114ec.
statement: A partial word is tested against the current room and the entire spent prefix. The original world is supplied. Current presentations do not change a past launch.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_every_finite_repetition_of_the_interior_exchange_keeps_the_full_original_service_with_three_keys
import Theorems.Thm_APFSeeker_the_actual_joint_reading_of_a_two_ring_family_is_its_tally_number_up_to_a_power_of_i

set_option autoImplicit false

namespace Seeker.Receiver311
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open APFOne.ReturnTest APFOne.TurnWriter
open APFMark.Inside (Wire twoModulators runWire sideAt)
open APFOccupant.AnyRings APFOccupant.Sum508
open Seeker.RingTest (D J rev)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Derivation (sameWord flatFinish)
open Seeker.Five097 (packed97 bits97 raw97 read97)
open Seeker.Groups097 (family97 group97 sum97)
open Seeker.Kin097 (testedAt97)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)
open Seeker.Trial150 (LocalWord)
open Seeker.Return304 (instruction push runOne)
open Seeker.Physical305
open Seeker.Original097 (joint97)
open APFOne.TicksBeforePair (site)
open APFOne.FirstPairRecord (start)
open Seeker.Persistence307 (paid finish)
open APFOccupant.Retains507 APFSib.ScopeSteps
open Seeker.HeldEnd097 (reading97)
open Seeker.Families090 (cellTest90)

def tally (r : Setting) := tallyN (present r)
def phaseClass (t : WayN 2 → ℤ) := JtSum [numN t]
/-- False off the represented classes. This is a predicate on tallies. A failed test writes nothing. -/
def question (C : NNReal) (q : WordFrom Fr gTwo) (t : WayN 2 → ℤ) : Prop :=
  ∃ r, reading97 (present r) = phaseClass t ∧
    (∃ z, Executes step q.2 (room r) z) ∧
    calibration gTwo (keys ∪ resource gTwo q) ≤ cap C gTwo

end Seeker.Receiver311
