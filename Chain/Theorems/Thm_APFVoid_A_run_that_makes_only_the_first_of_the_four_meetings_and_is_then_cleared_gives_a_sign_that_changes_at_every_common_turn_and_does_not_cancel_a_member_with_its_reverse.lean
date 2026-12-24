/-
name: APFVoid_A_run_that_makes_only_the_first_of_the_four_meetings_and_is_then_cleared_gives_a_sign_that_changes_at_every_common_turn_and_does_not_cancel_a_member_with_its_reverse
title: A run that makes only the first of the four meetings and is then cleared gives a sign that changes at every common turn, and does not cancel a member with its reverse
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 041, what a single occupants re-entry decides on 096 (Closet void/reentry-096), 23 December 2026, 15:25. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 leftOver, completed, whole, later, port, rotated, valueAt, flips, failsCancel: three meetings are still to come.
note: So a sign that always changes does not show that all have met. P10 is not claimed derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_ARunClearedAfterTheFirstMeeting
import Theorems.Thm_APFVoid_If_one_family_is_a_member_with_its_reverse_then_skipping_every_meeting_and_waiting_four_flights_leaves_the_very_same_room_and_the_same_paid_futures_as_the_full_run
import Definitions.Def_APFVoid_AWordThatHasSpentItsKeysAndStandsAtAListOfFlightsAndFourNeutralFlights

set_option autoImplicit false

noncomputable section

namespace Astra.OneContact096

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open EmissionMultiplicity (W source kept)

open JointReading096 (Family finalRoom measured unit)

open JointFlight096 (Slot route)

open Line096 LineWire096 Crossings096

open CommonLine096 (atCut played advanced)

open ContactRun096 (stepWord moved)

open SameStop096 (coast coasts Ends)

open TwoInputs096 (Phase answer)

theorem leftOver (a b : Family) (n : ℕ) :
    let s := atCut a b n
    let t := tab (moved s (hit s))
    (due (four t)).length=3 ∧ stop t=false := by
  simp only [hit,LocalChoice096.now,ContactRun096.carry,(CommonLine096.run a b n).2.2.2]
  exact ⟨rfl,rfl⟩

theorem completed (a b : Family) (n : ℕ) : Ends (short a b n) (output a b n) := by
  let s := atCut a b n
  have h := CommonLine096.run a b n
  have en : enabled (tab s) .bc=true := (CommonLine096.untouched a b n).2.1
  have first : Executes step (stepWord (hit s)) s (moved s (hit s)) :=
    (ContactRun096.exec _ _ _).mpr ⟨by simp [hit,LocalChoice096.now,permits,en],rfl⟩
  have r : (moved s (hit s)).1=(finalRoom [slot s]).1 :=
    ContactRun096.field s [] h.2.2.1 .bc
  have eq : ((moved s (hit s)).1,kept.2)=finalRoom [slot s] :=
    Prod.ext r (ContactRun096.booked _).symm
  have clean := HeldRoute096.cleanRun (moved s (hit s))
  rw [eq] at clean
  have stage : Ends (((played a b n).append (stepWord (hit s))).append HeldRoute096.clean)
      [slot s] := by
    refine ⟨(executes_append step _ _ _ _).mpr
      ⟨_,(executes_append step _ _ _ _).mpr ⟨_,h.1,first⟩,clean⟩,?_⟩
    rw [charge_append,charge_append,h.2.1,Finset.union_eq_left.mpr (ContactRun096.stepFee _),
      Finset.union_eq_left.mpr Banks096.cleanFee]
  exact coasts stage 3

theorem whole (a b : Family) (n : ℕ) (C : NNReal) :
    InClass C gTwo source ⟨gTwo,short a b n⟩ ↔ 3≤cap C gTwo :=
  (Banks096.price (completed a b n).2 C).trans (and_iff_right ⟨_,(completed a b n).1⟩)

theorem later (a b : Family) (n : ℕ) (C : NNReal) {g : Ctx} (v : Word Fr gTwo g) :
    InClass C gTwo source ⟨g,(short a b n).append v⟩ ↔
      InClass C gTwo source ⟨g,(route (output a b n)).append v⟩ :=
  SameStop096.same (completed a b n) (JointFlight096.whole _) rfl C v

theorem port (a b : Family) (n : ℕ) (C : NNReal) (way : Bool)
    (p : APFPaper6.TurnRule3.V3) (q : Bool) :
    InClass C gTwo source ⟨gTwo,(short a b n).append (.single (TwoRouteCounts096.probe way p q))⟩ ↔
    runs (TwoRouteCounts096.probe way p q) (finalRoom (output a b n)) ∧ 4≤cap C gTwo := by
  rw [later,JointReading096.paid]

private theorem rotated (x : Phase) (n : ℕ) :
    some (rot x n) = (CommonLine096.turn^[n] (some x)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : rot x (n+1)=rot x n+1 := Function.iterate_succ_apply' _ _ _
    rw [e,Function.iterate_succ_apply',← ih]; rfl

theorem valueAt (x y z w : Phase) (n : ℕ) (C : NNReal) (ok : 4≤cap C gTwo) :
    measured C (output [x,y] [z,w] n)=answer (rot y n,rot z n) := by
  have e : slot (atCut [x,y] [z,w] n)=some (rot y n,rot z n) := by
    rw [slot,(CommonLine096.run _ _ _).2.2.2]
    change JointReading096.encounter (CommonLine096.turn^[n] (some y))
      (CommonLine096.turn^[n] (some z))=_
    rw [← rotated,← rotated]; rfl
  rw [JointReading096.decoded C ok,output,e]
  simp [unit]

theorem flips (x y z w : Phase) (n : ℕ) (C : NNReal) (ok : 4≤cap C gTwo) :
    measured C (output [x,y] [z,w] (n+1)) = -measured C (output [x,y] [z,w] n) ∧
    measured C (output [x,y] [z,w] n) ≠ 0 := by
  have e (t : Phase) : rot t (n+1) = rot t n + 1 := Function.iterate_succ_apply' _ _ _
  rw [valueAt _ _ _ _ _ C ok,valueAt _ _ _ _ _ C ok,e,e]
  exact ⟨(TwoInputs096.turns _ _).2.1,by unfold answer; split <;> decide⟩

theorem failsCancel (x z w : Phase) (n : ℕ) (C : NNReal) (ok : 4≤cap C gTwo) :
    measured C (output [x,x+2] [z,w] n) ≠ Once096.reading [x,x+2] [z,w] C := by
  rw [(ContactTests096.cancel C ok x [z,w] (by simp)).1]
  exact (flips _ _ _ _ _ C ok).2

end Astra.OneContact096
