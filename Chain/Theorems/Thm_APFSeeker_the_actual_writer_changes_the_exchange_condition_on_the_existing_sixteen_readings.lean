/-
APF Foundation Ledger — private research, Seeker 267
name: APFSeeker_the_actual_writer_changes_the_exchange_condition_on_the_existing_sixteen_readings
title: The existing normalized readings on the actual home entries can detect exchange before the writer even on the original designated branch
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, record 200, APFOne, Reference252, Home263 and Order264.
statement: The existing normalized readings on the actual home entries can detect exchange before the writer even on the original designated branch. Supplied original world and source. The source and native timing choices are supplied.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_sixteen_normalized_tube_readings_are_unchanged_by_exchange_exactly_on_one_sign
import Theorems.Thm_APFSeeker_the_original_first_write_reaches_its_designated_class_from_a_mixed_input
import Theorems.Thm_APFSeeker_the_complete_raw_reference_allows_both_projected_answers_from_one_past
import Theorems.Thm_APFSeeker_an_early_make_changes_the_incoming_sign_status_and_keeps_the_same_complete_finish

set_option autoImplicit false

namespace Seeker.Raw267

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 jadd cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond gainPair swapJ)
open APFOne.CornerScalar (joint field num state)
open APFOne.WriterBoundary (addField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.Fork240 (history ready)
open Seeker.Source241 (written)
open Seeker.Arrival255 (src)
open Seeker.Home263 (start)
open Seeker.Order264 (cornerPath)
open Seeker.Return (satisfies cls)
open APFOne.LoadedInlet (fly)
open APFPaper6.TwoWaysGrid (gainPair)
open Seeker.Home263 (home)
open Seeker.Match128 (six)
open Seeker.Reference252 (localRing current unturned)
open Seeker.Contact249 (output headRead)
open Seeker.Origin248 (entrance)
open Seeker.RingTest (D J)

/-- These are the existing R4 numerical questions on a supplied joint.
They do not claim that the native word implements all the tube experiments. -/
theorem comparison (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (i t : Bool) :
    let x := start m t false
    let v := incoming m t false
    let w := written x
    history C hr (src m) (cornerPath m i t) (ready x) keys 3 ∧
    InClass C gTwo (src m) ⟨gTwo,cornerPath m i t⟩ ∧
    ¬ unchanged site site (here x) ∧ ¬ unchanged site site (here v) ∧
    (unchanged site site (here w) ↔ t = true) ∧
    (unchanged site site (here w) ↔ cls C w = (alignTwo C hr site).carrier) := by
  intro x v w
  obtain ⟨_,_,_,_,_,_,_,_,_,_,h,k,_,_,p,_,_,_,_,c⟩ := named C hc hr m i t
  have b : here v = arrival (reference m) t := beforeWrite m t false
  have a : unchanged site site (here w) ↔ t = true := by
    rw [table,p,b]
    exact (projected _ _).2.2.2
  have r := mixed m t
  exact ⟨h,k,fun l => r.1 ((table _ _ _).mp l),fun l => r.2.2.1 ((table _ _ _).mp l),
    a,a.trans c.symm⟩

end Seeker.Raw267
