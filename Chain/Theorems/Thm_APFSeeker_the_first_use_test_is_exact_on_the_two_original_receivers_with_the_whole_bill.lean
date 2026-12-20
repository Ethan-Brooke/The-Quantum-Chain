/-
APF Foundation Ledger — private research, Seeker 275
name: APFSeeker_the_first_use_test_is_exact_on_the_two_original_receivers_with_the_whole_bill
title: The earlier entry is necessary exactly when the first contact reads it on a paid continuation
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Contact272, Choice273 and Request274.
statement: The earlier entry is necessary exactly when the first contact reads it on a paid continuation. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_any_word_that_needs_the_earlier_entry_must_read_it_before_making_it
import Theorems.Thm_APFSeeker_selection_of_the_first_offer_is_exact_but_the_original_job_also_admits_bypass

set_option autoImplicit false

namespace Seeker.Prepare275

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond swapJ gainPair)
open APFPaper6.MarkGrid (tickField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Return (satisfies cls)
open APFOne.FieldContinuation (Tree answer terminal)
open Seeker.Source241 (written)
open Seeker.Fork240 (ready history)
open Seeker.Arrival255 (src)
open Seeker.Past245 (W)
open Seeker.Witness271 (four slot back inlet carry crossed lower low)
open Seeker.Fork240 (hops joined both endRoom finish close takeSide after first singleTest
  test readBoth entry check pos keeps readIff firstRun keptTask notPair freeHops)
open Seeker.Home263 (start toStart)
open Seeker.Home263 (outputField)
open Seeker.Raw267 (reference)
open Seeker.Contact272 (front atFirst atSecond checkTwo firstDone)
open Seeker.Choice273 (parallelRead parallelMake parallelTest parallelKey backHome returnFlight)
open APFPaper6.TwoWays (Joint2)
open Seeker.FieldLap130 (lap afterLap)
open Seeker.TickOrbit101 (tick clock)
open Seeker.Witness271 (atGate selected stamp)
open Seeker.Request274 (base packet secondLow secondCarry secondCross liftWay pickup seedWord
  planted bit paid approach response target request)
open Seeker.Match128 (six)
open Seeker.RingTest (D)
open Seeker.Home263 (lapOne)
open TwoWaysGrid (madeFirstF pairOpen)

theorem gap (C : NNReal) (hc : 1 ≤ C) (m : Memory) :
    differing (finishAt m true) (finishAt m false) := by
  have fld (q : Bool) := (serve C hc (respects C hc) m q).2.2.2.2
  have present := (lights C hc m true true).2.mpr ⟨rfl,rfl⟩
  have absent : (finishAt m false).1.1 (bit true) = false := by
    apply Bool.eq_false_iff.mpr
    exact fun h => Bool.false_ne_true (((lights C hc m false true).2.mp h).1)
  refine ⟨(fld true).trans (fld false).symm,(equalMarks m).symm,present,absent,?_⟩
  intro k ne
  have t := historyAt C hc m true
  have f := historyAt C hc m false
  apply Bool.eq_iff_iff.mpr
  rw [First224.bookLaw _ t.1,First224.bookLaw _ f.1,t.2.2.1,f.2.2.1]
  simp [bill,paid,bit,ne]

theorem subsetBill {g : Ctx} (v : Word Fr gTwo g) :
    bill false ∪ charge v ⊆ bill true ∪ charge v := by
  change four ∪ charge v ⊆ insert (Sum.inl (bit true)) four ∪ charge v
  rw [Finset.insert_union]
  exact Finset.subset_insert ..

theorem criterion (C : NNReal) (hc : 1 ≤ C) (m : Memory) {g : Ctx}
    (v : Word Fr gTwo g)
    (above : InClass C gTwo (src m) ⟨g,(trial m true).append v⟩) :
    InClass C gTwo (src m) ⟨g,(trial m false).append v⟩ ↔ ¬requiresOld v := by
  have a := ((historyAt C hc m true).2.2.2.2.2 v).mp above
  rw [(historyAt C hc m false).2.2.2.2.2 v,every v _ _ (gap C hc m)]
  have le : calibration gTwo (bill false ∪ charge v) ≤
      calibration gTwo (bill true ∪ charge v) := by
    change ((bill false ∪ charge v).card : NNReal) ≤ ((bill true ∪ charge v).card : NNReal)
    exact_mod_cast Finset.card_le_card (subsetBill v)
  rw [and_iff_left (le_trans le a.2),and_iff_right a.1]

end Seeker.Prepare275
