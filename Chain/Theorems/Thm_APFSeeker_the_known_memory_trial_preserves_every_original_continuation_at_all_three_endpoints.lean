/-
APF Foundation Ledger — original trial 091, record 161.
name: APFSeeker_the_known_memory_trial_preserves_every_original_continuation_at_all_three_endpoints
title: The known-memory trial preserves all original continuations at its three endpoints
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Record 161 typed end version 2, the original trial and its source-grounded master suppliers.
status: Restatement on the prescribed raw memory at the reached cut.
statement: The compensated word and both original services execute. The original
 profile, typed executions and raw retained data agree at each stated endpoint.
 Both histories keep the three keys, and each later word is tested at its reached finish.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed
 or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheEndpointComparisonAtTheKnownMemoryOfTrial091
import Theorems.Thm_APFSeeker_the_known_memory_trial_executes_both_original_services_at_their_named_finishes
import Theorems.Thm_APFSeeker_the_known_memory_turn_changes_the_field_at_the_reached_trial_cut
import Theorems.Thm_APFSeeker_a_suffix_after_a_reached_three_key_history_runs_from_its_finish_and_counts_the_spent_keys

set_option autoImplicit false
open APFPaper1.Continuation APFOne APFOne.OccupiedFlight APFOne.TurnWriter
open APFOne.TicksBeforePair (site)
open APFOne.FirstPairRecord (start)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Pair083 (named83 reached83)
open Seeker.Marks101 (source101)
open Seeker.Lineage091 (keptData91 atSix91 twiceWhole91)
open Seeker.Compensated105 (turnFixed turned fullWord)
open Seeker.Endpoints105 (writerAt endAt)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)

namespace Seeker.Record161

/-- The original phase operation on the prescribed trial-091 memory, including the
actual service, all three boundaries and the complete admission test for later words. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (side : Bool) :
    let launch := start site side named83
    let x := source101
    let y := turned x
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    Executes step Seeker.Return099.prefix99 launch x ∧
    Executes step (turnFixed x.2) x y ∧
    (∀ z : Room, Executes step (turnFixed x.2) z (turned z) ↔ z.2 = x.2) ∧
    y.1.2 = CornerScalar.field (0,1) x.1.2 ∧ y.1.2 = (act knock x).1.2 ∧
    y.1.2 ≠ x.1.2 ∧ sameEndpoint C y x ∧
    writerAt y = turned (writerAt x) ∧ sameEndpoint C (writerAt y) (writerAt x) ∧
    endAt y = turned (endAt x) ∧ sameEndpoint C (endAt y) (endAt x) ∧
    step gTwo gTwo (writer site) (atSix91 y) (writerAt y) ∧
    Executes step (pKeepTwo site).val.2 (writerAt y) (endAt y) ∧
    InClass C gTwo y sameWord.val ∧ Executes step sameWord.val.2 y (endAt y) ∧
    satisfies C hr (endAt y) ∧ Executes step fullWord launch (endAt y) ∧
    InClass C gTwo launch ⟨gTwo,fullWord⟩ ∧ charge fullWord = keys ∧
    (∀ ε, bill86 ε fullWord = 3*ε) ∧
    (Executes step twiceWhole91 launch (endAt x) ∧ satisfies C hr (endAt x) ∧
     InClass C gTwo launch ⟨gTwo,twiceWhole91⟩ ∧ charge twiceWhole91 = keys ∧
     ∀ ε, bill86 ε twiceWhole91 = 3*ε) ∧
    ∀ {h : Ctx} (w : Word Fr gTwo h),
      (InClass C gTwo launch ⟨h,fullWord.append w⟩ ↔
       InClass C gTwo launch ⟨h,twiceWhole91.append w⟩) ∧
      (InClass C gTwo launch ⟨h,fullWord.append w⟩ ↔
       (∃ z, Executes step w (endAt y) z) ∧ calibration gTwo (keys ∪ charge w) ≤ cap C gTwo) ∧
      (InClass C gTwo launch ⟨h,twiceWhole91.append w⟩ ↔
       (∃ z, Executes step w (endAt x) z) ∧ calibration gTwo (keys ∪ charge w) ≤ cap C gTwo) := by
  intro launch x y
  obtain ⟨joint,member,approach,rotate,write,keep,allowed,serve,task,whole,ad,keysTurn,bill⟩ :=
    Seeker.Compensated105.named C hc hr side
  obtain ⟨control,taskControl,adControl,keysControl,billControl⟩ :=
    Seeker.Endpoints105.control C hc hr side
  have edges := Seeker.Endpoints105.writeAndFinish x
  have atWriter : sameEndpoint C (writerAt y) (writerAt x) := by
    rw [show writerAt y = turned (writerAt x) from edges.1]
    exact Seeker.Compensated105.endpointComparison C (writerAt x)
  have atFinish : sameEndpoint C (endAt y) (endAt x) := by
    rw [show endAt y = turned (endAt x) from edges.2]
    exact Seeker.Compensated105.endpointComparison C (endAt x)
  refine ⟨joint,member,approach,rotate,fun z => Seeker.Compensated105.fixedSectorIff _ z,
    rfl,(Seeker.Whole099.fieldTurn99 _).symm,Seeker.Compensated105.namedMoves,
    Seeker.Compensated105.endpointComparison C x,edges.1,atWriter,edges.2,atFinish,
    write,keep,allowed,serve,task,whole,ad,keysTurn,bill,
    ⟨control,taskControl,adControl,keysControl,billControl⟩,?_⟩
  intro h w
  have operated := Seeker.Ring109.suffixAfterThreeKeys C _ whole keysTurn w
  have original := Seeker.Ring109.suffixAfterThreeKeys C _ control keysControl w
  exact ⟨operated.trans ((and_congr_left fun _ => atFinish.2.2 ⟨h,w⟩).trans original.symm),
    operated, original⟩

end Seeker.Record161
