/-
APF Foundation Ledger — private research, Seeker 226
name: APFSeeker_the_next_tube_tick_reads_the_relative_quarter_on_the_same_served_trial
title: A native choice of either detector side tests the reached quarter pair and preserves service at five keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, Sib 559, TrialField140, Trial142, Seeker 225.
statement: A native choice of either detector side tests the reached quarter pair and preserves service at five keys. Initial tables and word choices are supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_only_one_side_of_the_common_linked_detector_can_write_and_both_sides_use_one_fresh_key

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

private theorem blankAt (k : Fin 2) (a d : Bool) :
    (meet k a).1.1.1 (entry pickup d) = false := by
  have ne : entry pickup d ≠ entry (loc a) a := by cases a <;> cases d <;> decide
  rw [(bookAt k a).1,Function.update_of_ne ne]
  rfl

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool)
    (k : Fin 2) (a d : Bool) :
    let x := liftRoom tubeFormLinks (start site b named83)
    let s := meet k a
    let z := terminal d s
    let w := (route k a).append (ask d)
    HeldGrid138.OriginalRun C hr b k ∧
    Executes stepQO (route k a) x s ∧ Return.satisfies C hr (s.1.1,s.2) ∧
    (InClassQO C gTwo x ⟨gTwo,route k a⟩ ↔ 4 ≤ cap C gTwo) ∧
    s.1.1.1 (entry pickup d) = false ∧ charge w = spent a d ∧
    (InClassQO C gTwo x ⟨gTwo,w⟩ ↔ d = (!a) ∧ 5 ≤ cap C gTwo) ∧
    (d = (!a) → Executes stepQO w x z ∧ z.1.1.1 (entry pickup d) = true ∧
      z.2 = s.2 ∧ Return.satisfies C hr (z.1.1,z.2) ∧
      (∀ ε, bill86 ε w = 5 * ε) ∧ (InClassQO C gTwo x ⟨gTwo,w⟩ ↔ 5 ≤ cap C gTwo) ∧
      ∀ {t : Ctx} (v : Word Fr gTwo t), InClassQO C gTwo x ⟨t,w.append v⟩ ↔
        (∃ y, Executes stepQO v z y) ∧ calibration gTwo (spent a d ∪ charge v) ≤ cap C gTwo) := by
  intro x s z w
  obtain ⟨service,_,_,_,e,ok,_,_,_,pay,_,ad,next⟩ := journey C hc hr b k a
  obtain ⟨u,_,total⟩ := chargeAsk a d
  have union : four a ∪ charge (ask d) = spent a d := by
    rw [u,Finset.union_comm,Finset.singleton_union]
    rfl
  have bill : charge w = spent a d := by rw [charge_append,pay,union]
  have iffTest : (∃ y, Executes stepQO (ask d) s y) ↔ d = (!a) :=
    ⟨fun ⟨y,h⟩ => ((testRun k a d y).mp h).1,
     fun h => ⟨z,(testRun k a d z).mpr ⟨h,rfl⟩⟩⟩
  refine ⟨service,e,ok,ad,blankAt k a d,bill,?_,?_⟩
  · exact (next (ask d)).trans (and_congr iffTest (by rw [union,total]))
  · intro yes
    have ex : Executes stepQO w x z := join e ((testRun k a d z).mpr ⟨yes,rfl⟩)
    obtain ⟨on,marks,kept⟩ := retention C hr d s ok
    exact ⟨ex,on,marks,kept,price C w ex _ 5 bill total⟩

end Seeker.Tube226
