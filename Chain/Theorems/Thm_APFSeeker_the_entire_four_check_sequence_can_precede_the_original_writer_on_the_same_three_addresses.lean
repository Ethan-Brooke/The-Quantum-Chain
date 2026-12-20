/-
APF Foundation Ledger — private research, Seeker 246
name: APFSeeker_the_entire_four_check_sequence_can_precede_the_original_writer_on_the_same_three_addresses
title: The actual four tests precede the one writer with the entire original task and later word budget
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33 Q4C, K4 row 2272, Seeker 231 and 245, records 196, 198 and 214.
statement: The actual four tests precede the one writer with the entire original task and later word budget. Original world supplied. Comparisons on the declared cuts only.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_four_tests_can_be_inserted_before_reset_without_changing_the_inlet_or_book
import Theorems.Thm_APFSeeker_the_four_actual_arrays_recover_the_mark_product_and_the_second_turn_from_sign_coincidences

set_option autoImplicit false

namespace Seeker.Read246

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.RingTest (D readD)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open APFMark.Inside (signZ)
open Seeker.Fork240 (factors ready history)
open Seeker.Source241 (reaches opposed alive)
open Seeker.Raw243 (native reset)
open Seeker.Past245
open Seeker.Loader244 (inlet)
open Seeker.Knock132 (nativeWord)
open APFSib.JointSheets
open Seeker.Sheet222 (joint)
open Seeker.Test231 (twice testWord checked finish nextCut lastCut)
open Seeker.Homes223 (toJ toN)

/-- One fixed choice of the four offered raw arrays for this history. Tests
that fail are never executed as a way of choosing the correct offer. -/
theorem withChecks (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (s u z : Room) (a : W) (p : Joint2) (b : opposed p ∧ alive p)
    (first : Executes step a s u) (hu : stable u)
    (go : Executes step twiceHere u z) (hz : stable z)
    (lim : charge (a.append twiceHere) ⊆ keys)
    (blank : ∀ j, z.1.1 j = false) (grid : z.1.2 = inlet p) :
    let A := joint z.2
    let pre := (a.append twiceHere).append (offerAll A)
    let v := pre.append closeWord
    exposed z ∧ Executes step pre s (endCheck z) ∧ (endCheck z).1 = z.1 ∧
    (let Y := joint (finish A (twice A) z).2
     unpack A Y = toJ (pairOf (native u.2) (native z.2)) ∧
     unpack A Y = APFTwoG.TwoWays.pairOf (toN (native u.2)) (toN (native z.2))) ∧
    Executes step (reset.append (FieldLap130.lap false)) (endCheck z) (launch p) ∧
    reaches C hr (launch p) ∧ InClass C gTwo s ⟨gTwo,v⟩ ∧
    history C hr s v (ready (launch p)) keys 3 := by
  intro A pre v
  have seen := expose z hz
  obtain ⟨e,k,_⟩ := tested z seen
  have run : Executes step pre s (endCheck z) :=
    (executes_append step _ _ _ _).mpr
      ⟨z,(executes_append step _ _ _ _).mpr ⟨u,first,go⟩,e⟩
  have cost : charge pre ⊆ keys := by
    unfold pre
    rw [charge_append]
    exact Finset.union_subset lim (serialCost _ _ _ _)
  have ck : ∀ j, (endCheck z).1.1 j = false := by rw [k]; exact blank
  have g : (endCheck z).1.2 = inlet p := by rw [k]; exact grid
  refine ⟨seen,run,k,?_,closeNow C hc hr p b pre run cost ck g⟩
  intro Y
  have agree : Y = twice A := (edge z hz A (twice A) rfl rfl).2.1
  rw [agree]
  exact actualDecode u z hu go

end Seeker.Read246
