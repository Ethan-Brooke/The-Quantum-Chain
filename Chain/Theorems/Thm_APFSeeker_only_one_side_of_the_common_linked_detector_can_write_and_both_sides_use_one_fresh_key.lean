/-
APF Foundation Ledger — private research, Seeker 226
name: APFSeeker_only_one_side_of_the_common_linked_detector_can_write_and_both_sides_use_one_fresh_key
title: Each side can register and retain the positive answer of the next linked tick at the same price
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, Sib 559, TrialField140, Trial142, Seeker 225.
statement: Each side can register and retain the positive answer of the next linked tick at the same price. Initial tables and word choices are supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_paid_tube_flights_share_a_reference_but_differ_by_a_quarter_at_its_partner
import Definitions.Def_APFSeeker_TheTwoSidesOfOneTubeDetector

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

theorem chargeAsk (a d : Bool) :
    charge (ask d) = {key pickup d} ∧ key pickup d ∉ four a ∧
    calibration gTwo (spent a d) = 5 := by
  have p := charge_append ((flight 1).append (get pickup d)) (fly 1 2)
  rw [(travel 1 2 (here 0)).2.1,Finset.union_empty,charge_append (flight 1) (get pickup d),
    Trial142.flightCharge,Finset.empty_union,(keysOf _ _).1] at p
  have n : key pickup d ∉ four a := by
    rw [four,Finset.mem_insert]
    exact not_or.mpr ⟨by cases a <;> cases d <;> decide,(keysOf pickup d).2⟩
  refine ⟨p,n,?_⟩
  have fourCount : ((four a).card : NNReal) = 4 := (totals a).1
  change ((insert (key pickup d) (four a)).card : NNReal) = 5
  rw [Finset.card_insert_of_notMem n,Nat.cast_add,fourCount]
  norm_num

theorem testGuard (k : Fin 2) (a d : Bool) :
    runsQO (make pickup d) (reached 1 (meet k a)) ↔ d = (!a) := by
  have f := (atMeet k a).1
  have l := (atMeet k a).2
  change TwoWaysGrid.openFirstAt pickup d
    (APFSib.Links.tickFirstThrough 1 ((meet k a).1.2.1 1) (meet k a).1.1.2) ↔ _
  rw [l,f,Native142.sliceTick,sliceOpen]
  change firstOpen d (flow 1 (chosen a) 6 pickup) ↔ _
  rw [atRead]
  cases a <;> cases d <;> simp only [firstOpen] <;> decide

theorem testRun (k : Fin 2) (a d : Bool) (y : StQ gTwo) :
    Executes stepQO (ask d) (meet k a) y ↔ d = (!a) ∧ y = terminal d (meet k a) := by
  have startRun := Trial142.flightRun 1 (meet k a)
  have lastRun := (travel 1 2 (actQO (make pickup d) (reached 1 (meet k a)))).1
  constructor
  · intro e
    obtain ⟨u,b,r⟩ := (executes_append stepQO ((flight 1).append (get pickup d))
      (fly 1 2) _ _).mp e
    obtain ⟨v,t,m⟩ := (executes_append stepQO (flight 1) (get pickup d) _ _).mp b
    have eq := Trial142.uniqueEnd _ t startRun
    subst v
    obtain ⟨g,h⟩ := (getIff _ _ _ _).mp m
    subst u
    exact ⟨(testGuard k a d).mp g,Trial142.uniqueEnd _ r lastRun⟩
  · rintro ⟨g,rfl⟩
    have r := (getIff (reached 1 (meet k a)) _ pickup d).mpr
      ⟨(testGuard k a d).mpr g,rfl⟩
    exact join (join startRun r) lastRun

theorem retention (C : NNReal) (hr : Respects C) (d : Bool) (x : StQ gTwo)
    (ok : Return.satisfies C hr (x.1.1,x.2)) :
    let z := terminal d x
    z.1.1.1 (entry pickup d) = true ∧ z.2 = x.2 ∧
    Return.satisfies C hr (z.1.1,z.2) := by
  intro z
  have keep := (travel 1 2 (actQO (make pickup d) (reached 1 x))).2.2
  have book : z.1.1.1 = Function.update x.1.1.1 (entry pickup d) true := keep.1
  have marks : z.2 = x.2 := keep.2.1
  refine ⟨(congrFun book _).trans (Function.update_self ..),marks,
    Link226.task C hr (x.1.1,x.2) (z.1.1,z.2) ok ?_ marks⟩
  change z.1.1.1 (TiedGrid.pairRec (0,0) site false) = _
  rw [book,Function.update_of_ne (by simp [entry,TiedGrid.wayRec,TiedGrid.pairRec])]

end Seeker.Tube226
