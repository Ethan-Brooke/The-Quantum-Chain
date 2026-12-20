/-
APF Foundation Ledger — private research, Seeker 275
name: APFSeeker_a_common_successful_word_using_the_address_reunites_the_receivers
title: A common successful continuation reunites the full rooms exactly when it uses the parallel entry
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Contact272, Choice273 and Request274.
statement: A common successful continuation reunites the full rooms exactly when it uses the parallel entry. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_first_use_test_is_exact_on_the_two_original_receivers_with_the_whole_bill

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

theorem outcome {g h : Ctx} (w : Word Fr g h) :
    ∀ {x y : St g} {a b : St h}, differing x y → Executes step w x a →
      Executes step w y b → a = b ∨ differing a b := by
  induction w with
  | nil =>
    rintro x y a b d rfl rfl
    exact Or.inr d
  | cons f w ih =>
    rintro x y a b d ⟨_,⟨rx,rfl⟩,ea⟩ ⟨_,⟨ry,rfl⟩,eb⟩
    obtain ⟨same,diff⟩ := delta f x y d rx ry
    by_cases p : uses f
    · rw [same p] at ea
      exact Or.inl ((Pair083.reached83 _ ea).symm.trans (Pair083.reached83 _ eb))
    · exact ih (diff p) ea eb

theorem reunite (C : NNReal) (hc : 1 ≤ C) (m : Memory) {g : Ctx}
    (v : Word Fr gTwo g) {a b : St g}
    (ea : Executes step v (finishAt m true) a)
    (eb : Executes step v (finishAt m false) b) :
    (a = b ↔ Sum.inl parallelKey ∈ charge v) ∧
    (a = b ↔ bill true ∪ charge v = bill false ∪ charge v) := by
  have d := gap C hc m
  have t : a.1.1 parallelKey = true :=
    (First224.bookLaw _ ea _).mpr (Or.inl d.2.2.1)
  have u := First224.bookLaw _ eb parallelKey
  rw [d.2.2.2.1,Bool.false_eq_true,false_or] at u
  have eq : a = b ↔ Sum.inl parallelKey ∈ charge v := by
    constructor
    · intro e
      rw [e] at t
      exact u.mp t
    · intro k
      rcases outcome v d ea eb with yes | no
      · exact yes
      · exact (Bool.false_ne_true (no.2.2.2.1.symm.trans (u.mpr k))).elim
  refine ⟨eq,eq.trans ?_⟩
  change _ ↔ insert (Sum.inl parallelKey) four ∪ charge v = four ∪ charge v
  rw [Finset.insert_union]
  have absent : (Sum.inl parallelKey : Rec gTwo) ∉ four := by
    rw [four,show keys = resource gTwo (pKeepTwo site).val from rfl,
      ServingMotion.original_records]
    decide
  constructor
  · intro yes
    exact Finset.insert_eq_of_mem (Finset.mem_union.mpr (Or.inr yes))
  · intro yes
    have k : Sum.inl parallelKey ∈ four ∪ charge v := by
      rw [← yes]
      exact Finset.mem_insert_self ..
    exact (Finset.mem_union.mp k).resolve_left absent

end Seeker.Prepare275
