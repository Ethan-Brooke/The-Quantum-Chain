/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_the_recorded_fourth_address_level_is_an_instance_of_the_chains_phase_predicate
title: The level acquired on the named field trial satisfies the chain's phase predicate
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Master row 746, the original field number, and the fourth-address acquisition on the named trial.
status: Sib's phase predicate on four Gaussian coordinates and the two original B06 field routes.
statement: The level of the selected field projector is phase invariant. Its presence somewhere in the incoming slice is equivalent to the native make and reread on the two prescribed routes.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_K2_clause_10_under_record_153_every_states_reading_of_every_effect_is_a_record_of_the_number_and_numbers_records_read_alike_give_every_reading_alike
import Theorems.Thm_APFSeeker_the_incoming_field_selects_the_fourth_address_record_on_the_original_served_trial

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFOccupant.RingWords (toCN)
open APFSib.K2Readout (state)
open Seeker.Dispatch (Room)
open Seeker.Derivation (flatFinish sameWord)
open Seeker.Reuse116 (depth finish)
open Seeker.Record119 (bit read)
open Seeker.Radius102 (test elapsed)
open Seeker.Coupling (height)
open Seeker.Return (satisfies)

namespace Seeker.Field121

theorem phaseLevel : APFOccupant.Records.PhaseRecord
    (fun x : APFOccupant.Records.X 4 => state (toCN x) addressEffect = 32) :=
  APFSib.K2Readout.every_states_reading_of_every_effect_is_a_record addressEffect 32

theorem phaseAndAcquisition (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (base : Room) (m : Seeker.Contact.Memory)
    (run : Executes step sameWord.val.2 base (flatFinish m)) (ad : InClass C gTwo base sameWord.val)
    (task : satisfies C hr (flatFinish m)) (b : Bool) (q : V3)
    (high : height q = elapsed (depth b .onward) .first) (r : Seeker.Reuse116.Route)
    (choice : r = .onward ∨ r = .recover) :
    let level := fun x : APFOccupant.Records.X 4 => state (toCN x) addressEffect = 32
    let y := finish b r (flatFinish m)
    APFOccupant.Records.PhaseRecord level ∧
      ((∃ z, Executes step ((test .first q).append (read q)) y z ∧ bit q z = true) ↔
        ∃ p : V3, level (fieldNumber (y.1.2 p q))) :=
  ⟨phaseLevel,recordsLevel C hc hr base m run ad task b q high r choice⟩

end Seeker.Field121
