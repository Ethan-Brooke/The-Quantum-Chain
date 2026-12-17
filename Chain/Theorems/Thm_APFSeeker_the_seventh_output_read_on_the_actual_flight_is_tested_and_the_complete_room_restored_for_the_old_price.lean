/-
APF Foundation Ledger — private research, Seeker 216
name: APFSeeker_the_seventh_output_read_on_the_actual_flight_is_tested_and_the_complete_room_restored_for_the_old_price
title: The original positive test reads either predicted gate-seven value with restoration and spent-prefix admission
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, original held ring 132 and 150, Seeker 213 and 215, Sib 510 and 523.
statement: The original positive test reads either predicted gate-seven value with restoration and spent-prefix admission. The word schedule is chosen. A computed site operation has no execution claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_one_counted_ring_turn_after_each_flight_keeps_the_original_grid_and_the_entire_budget

set_option autoImplicit false

namespace Seeker.Mark216
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField zeroJ tickSecond)
open APFOne.TicksBeforePair (site)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.LoadedInlet (fly)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete home)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Prepare150 (atPhase reached knocks nextPhase)
open Seeker.Lineage091 (move91 flightWord91)
open Seeker.Mirror209 Seeker.Profile210 Seeker.Relay212 Seeker.Hands213 Seeker.Scope214
open Seeker.Return215 APFSib.MirrorNode
open Complex Matrix
open scoped ComplexConjugate
noncomputable section

theorem phase (a : ℕ) (init : atPhase 0 (startAt a) 0) (n : ℕ) :
    gateSeven (room a n) = Interface149.eight (nextPhase 0 n) 7 := by
  have e := Prepare150.go 0 (startAt a) 0 init n
  change context89 (Prepare150.reached 0 n (startAt a)).2 0 = _ at e
  exact congrArg (fun v : APFPaper5.K1.SideAndRing.St => v.2 7) e

theorem readBack (a n : ℕ) (b : Bool) (z : Room) :
    Executes step (offer b) (room a n) z ↔ gateSeven (room a n) = b ∧ z = room a n :=
  Tap150.calibratedIff 8 b _ _ _ (congrFun (kept a n) 0)

theorem readTrial (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool)
    (a n : ℕ) (s : Bool) :
    (InClass C gTwo (launch b) ⟨gTwo,(path a n).append (offer s)⟩ ↔
      gateSeven (room a n) = s) ∧
    Complete C hr b ((path a n).append (offer (gateSeven (room a n)))) (room a n) := by
  have h := history C hc hr b a n
  have k (t : Bool) (e : gateSeven (room a n) = t) :
      Complete C hr b ((path a n).append (offer t)) (room a n) :=
    paid h (offer t) ((readBack _ _ _ _).2 ⟨e,rfl⟩)
      (Tap150.calibratedCost 8 t _) h.2.2.1
  refine ⟨⟨fun j => ?_,fun e => (k s e).2.1⟩,k _ rfl⟩
  obtain ⟨⟨z,run⟩,_⟩ := (h.2.2.2.2.2 (offer s)).mp j
  exact ((readBack a n s z).mp run).1

theorem offset (a : ℕ) (init : atPhase 0 (startAt a) 0) (n : ℕ) :
    let y := Prepare150.reached 0 2 (room a n)
    y.1 = (room a n).1 ∧ gateSeven y = !(gateSeven (room a n)) := by
  intro y
  have p : atPhase 0 (room a n) (nextPhase 0 n) := Prepare150.go 0 (startAt a) 0 init n
  have t : context89 y.2 0 = _ := Prepare150.go 0 (room a n) _ p 2
  have neg : ∀ v : Interface149.Phase,
      Interface149.eight (nextPhase v 2) 7 = !(Interface149.eight v 7) := by decide +kernel
  refine ⟨still _ _,?_⟩
  rw [phase a init n,← neg]
  exact congrArg (fun z : APFPaper5.K1.SideAndRing.St => z.2 7) t

theorem delayed (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool)
    (a n : ℕ) :
    let x := room a n
    let y := Prepare150.reached 0 2 x
    let v := (path a n).append (knocks 0 2)
    Complete C hr b v y ∧
    Complete C hr b (v.append (offer (gateSeven y))) y := by
  intro x y v
  have k := history C hc hr b a n
  have own : y.2.1 = home.2.1 := (Prepare150.own 0 2 x).trans (kept a n)
  have met := Prepare150.task C hr 0 2 x
    (fun j => by
      change LawsOfForm.value ((room a n).2.1 j) = true
      rw [kept]
      exact Knock132.ownAtSettlement Seeker.Pair083.named83 j) k.2.2.1
  have run : Complete C hr b v y :=
    paid k (knocks 0 2) (Prepare150.runs 0 x 2) (Prepare150.cost 0 2) met
  refine ⟨run,paid run _ ?_ (Tap150.calibratedCost 8 (gateSeven y) _) met⟩
  exact (Tap150.calibratedIff 8 _ _ y y (congrFun own 0)).2 ⟨rfl,rfl⟩

end

end Seeker.Mark216
