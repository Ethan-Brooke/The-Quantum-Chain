/-
APF Foundation Ledger — private research, Seeker 226
name: APFSeeker_the_two_paid_tube_flights_share_a_reference_but_differ_by_a_quarter_at_its_partner
title: Two selections from one serviced cut give a common reference and a quarter turn on four keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, Sib 559, TrialField140, Trial142, Seeker 225.
statement: Two selections from one serviced cut give a common reference and a quarter turn on four keys. Initial tables and word choices are supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_readings_of_one_tick_turn_only_the_second_of_two_tested_entries
import Theorems.Thm_APFSeeker_the_two_filters_and_common_tube_detector_use_distinct_addresses

set_option autoImplicit false

namespace Seeker.Tube226

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open APFOne.TubeForm (tubeFormLinks)
open APFSib.Undoing (nudgedTube)
open Seeker.TrialField140 (liftRoom setFirst)
open Seeker.Trial142 (served reached context flight)
open Seeker.Pair083 (named83)
open Seeker.Dispatch (keys)
open Seeker.Price086 (bill86)
open APFPaper6.TwoWaysGrid (JField zeroJ)
open Seeker.Trial142 (clock tick)
open APFPaper6.TwoWays (Joint2 firstOpen gainFirst)
open Seeker.Native142 (slice)

open APFSib.Place (toC)
open scoped ComplexConjugate

theorem join {g h j : Ctx} {w : Word Fr g h} {v : Word Fr h j}
    {x : StQ g} {y : StQ h} {z : StQ j}
    (e : Executes stepQO w x y) (f : Executes stepQO v y z) :
    Executes stepQO (w.append v) x z := (executes_append stepQO w v x z).mpr ⟨y,e,f⟩

theorem firstTick (k : Fin 2) (a : Bool) :
    Executes stepQO (get (loc a) a) (here k) (arm k a) ∧
    (arm k a).1.1.2 = slice (chosen a) := by
  have f : (here k).1.1.2 = slice (Native142.value tubeFormLinks 1) :=
    Trial142.physicalField 1 tubeFormLinks k
  refine ⟨(getIff _ _ _ _).mpr ⟨?_,rfl⟩,extract _ _ f _ _⟩
  change TwoWaysGrid.openFirstAt (loc a) a (here k).1.1.2
  rw [f,sliceOpen]
  exact canStart a

theorem atMeet (k : Fin 2) (a : Bool) :
    (meet k a).1.1.2 = slice (flow 1 (chosen a) 5) ∧
    (meet k a).1.2.1 = tubeFormLinks := by
  have l : (arm k a).1.2.1 = tubeFormLinks := rfl
  have e := (travel 1 5 (arm k a)).2.2.2.2
  exact ⟨field 1 5 (arm k a) _ (firstTick k a).2 l,(congrArg Prod.fst e).trans l⟩

theorem actualQuarter (k : Fin 2) :
    let J := fun a => (meet k a).1.1.2 focus site
    (∀ a, toC (J a) (0,0) = 4 ∧ toC (J a) (1,0) = (if a then 4 else -4 * Complex.I)) ∧
    (¬ ∃ (c : Bool → ℂ) (s : Fin 2 → ℂ), ∀ a i,
      conj (toC (J a) (i,0)) = c a * s i * toC (J a) (i,0)) := by
  intro J
  have h (a : Bool) : J a = flow 1 (chosen a) 5 focus := by
    change (meet k a).1.1.2 focus site = _
    rw [(atMeet k a).1]
    simp [slice]
  refine ⟨fun a => ?_,noCommonLaw J h⟩
  rw [h]
  exact complexPair a

theorem bookAt (k : Fin 2) (a : Bool) :
    (meet k a).1.1.1 = Function.update (served k).1.1 (entry (loc a) a) true ∧
    (meet k a).2 = (served k).2 := by
  have h := (travel 1 5 (arm k a)).2.2
  exact ⟨h.1,h.2.1⟩

theorem journey (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2)
    (a : Bool) :
    let x := liftRoom tubeFormLinks (start site b named83)
    let s := meet k a
    let w := route k a
    HeldGrid138.OriginalRun C hr b k ∧
    InClassQO C gTwo x ⟨gTwo,Knock132.wholeWord k⟩ ∧
    Executes stepQO (splitAt k) x (here k) ∧ charge (splitAt k) = keys ∧
    Executes stepQO w x s ∧ Return.satisfies C hr (s.1.1,s.2) ∧
    (here k).1.1.1 (entry (loc a) a) = false ∧
    s.1.1.1 (entry (loc a) a) = true ∧ s.1.1.1 (entry pickup false) = false ∧
    charge w = four a ∧ (∀ ε, bill86 ε w = 4 * ε) ∧
    (InClassQO C gTwo x ⟨gTwo,w⟩ ↔ 4 ≤ cap C gTwo) ∧
    ∀ {t : Ctx} (u : Word Fr gTwo t), InClassQO C gTwo x ⟨t,w.append u⟩ ↔
      (∃ z, Executes stepQO u s z) ∧ calibration gTwo (four a ∪ charge u) ≤ cap C gTwo := by
  intro x s w
  obtain ⟨service,all⟩ := TrialField140.named C hc hr b k
  obtain ⟨run,ad,_⟩ := all tubeFormLinks
  obtain ⟨ok,old⟩ := Link226.originalData C hr b k service
  obtain ⟨c,r,_,_⟩ := charges k a old
  have first : Executes stepQO (splitAt k) x (here k) :=
    join run (Trial142.flightRun 1 (liftRoom tubeFormLinks (served k)))
  have e : Executes stepQO w x s := join (join first (firstTick k a).1) (travel 1 5 (arm k a)).1
  have book := bookAt k a
  have kept : Return.satisfies C hr ((meet k a).1.1,(meet k a).2) := by
    refine Link226.task C hr (served k) ((meet k a).1.1,(meet k a).2) ok ?_ book.2
    change (meet k a).1.1.1 (TiedGrid.pairRec (0,0) site false) = _
    rw [book.1,Function.update_of_ne (by simp [entry,TiedGrid.wayRec,TiedGrid.pairRec])]
  have empty : ∀ p d, (served k).1.1 (entry p d) = false := fun _ _ => rfl
  refine ⟨service,ad,first,c,e,kept,empty (loc a) a,?_,?_,r,price C w e (four a) 4 r (totals a).1⟩
  · exact (congrFun book.1 (entry (loc a) a)).trans (Function.update_self ..)
  · have ne : entry pickup false ≠ entry (loc a) a := by cases a <;> decide
    change (meet k a).1.1.1 (entry pickup false) = false
    rw [book.1,Function.update_of_ne ne,empty]

end Seeker.Tube226
