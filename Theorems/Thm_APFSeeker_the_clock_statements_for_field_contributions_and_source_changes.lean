/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 158
name: APFSeeker_the_clock_statements_for_field_contributions_and_source_changes
title: Clock in the field contributions and source changes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 158, Clock158.lean and its original source and build records.
statement: Establishes clock results for field contributions and source changes, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheClockForFieldContributionsAndSourceChanges

set_option autoImplicit false

open APFOne APFOne.OccupiedFlight APFPaper1.Continuation

open APFPaper6 APFOne.TurnWriter

open APFPaper6.TwoWaysGrid (gainPair zeroJ)

open Seeker.Dispatch (Room keys)

open Seeker.Trial150 (Complete LocalWord)

open Seeker.Signal152 (delivered)

open Seeker.FieldLap130 (lap afterLap)

open Seeker.NativeFlight134 (flight endRoom advance)

open Seeker.TwoHomes145 (remote)

namespace Seeker.Clock158

theorem duration (side : Bool) :
    (Schedule157.actions (preflight side)).length = 6 ∧
    (Schedule157.actions ((preflight side).append flight)).length = 30 := by cases side <;> exact ⟨rfl,rfl⟩

theorem flightReceipt (C : NNReal) (hr : Respects C) (b side : Bool)
    (w : LocalWord) (s : Room) (base : Complete C hr b w s) :
    Complete C hr b ((w.append (preflight side)).append flight) (arrival side s) := by
  apply Relay157.continued
  apply Trial152.appendPaid C hr b _ _ _ _ base
  · exact (executes_append step _ _ _ _).mpr ⟨_, FieldLap130.run true _,FieldLap130.run side _⟩
  · simp only [preflight,charge_append,FieldLap130.cost,Finset.union_empty,Finset.empty_subset]
  · exact FieldLap130.task C hr side _ (FieldLap130.task C hr true s base.2.2.1)

private theorem moveSecond (s : Room) :
    endRoom (afterLap false s) = afterLap false (endRoom s) := by
  simp only [endRoom,advance,FieldLap130.lapsCommute]

theorem darkRow (n : Fin 4) (t : Bool) (q : TurnRule3.V3) :
    (arrival false (delivered n t)).1.2 remote q = zeroJ := by
  let first := endRoom (afterLap true (delivered n t))
  have off (v : TurnRule3.V3) : first.1.2 remote v = zeroJ := (Offer157.arrivalEntries n t).2 v
  change (endRoom (afterLap false (afterLap true (delivered n t)))).1.2 remote q = _
  rw [moveSecond]
  exact (FieldLap130.oppositeCoordinate first (blank first) remote q).2 off

theorem darkWriter (n : Fin 4) (t : Bool) :
    ¬ runs (writer remote) (arrival false (delivered n t)) := by
  change ¬ (gainPair false ((arrival false (delivered n t)).1.2 remote remote) ≠ _)
  rw [darkRow]
  decide

theorem noDarkRecord (n : Fin 4) (t : Bool) (z : Room) :
    ¬ Executes step Receiver153.listen (arrival false (delivered n t)) z := by
  intro h
  obtain ⟨_,⟨_,make,_⟩,_⟩ := (executes_append step _ _ _ _).mp h
  exact darkWriter n t make.1

end Seeker.Clock158
