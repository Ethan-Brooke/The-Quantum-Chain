/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 158
name: APFSeeker_the_switch_statements_for_field_contributions_and_source_changes
title: Switch in the field contributions and source changes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 158, Switch158.lean and its original source and build records.
statement: The matching leaf is admitted as an original word, with its full past. Both wirings and even the constant wirings satisfy the original carried task.
-/
import Definitions.Def_APFSeeker_TheSwitchForFieldContributionsAndSourceChanges

set_option autoImplicit false

open APFOne APFOne.OccupiedFlight APFPaper1.Continuation

open Seeker.Dispatch (Room)

open Seeker.Trial150 (Complete LocalWord)

open Seeker.Signal152 (target loaded delivered)

open Seeker.Clock158 (preflight arrival)

open Seeker.NativeFlight134 (flight)

namespace Seeker.Switch158

private theorem preRun (side : Bool) (s : Room) :
    Executes step (preflight side) s (Clock158.cut side s) :=
  (executes_append step _ _ _ _).mpr ⟨_,FieldLap130.run true _,FieldLap130.run side _⟩

theorem leafIff (wiring : Bool → Bool) (a sender : Bool) (s z : Room) (bits : Matched s sender) :
    Executes step (leaf wiring a) s z ↔ a = sender ∧ z = arrival (wiring a) s := by
  constructor
  · intro run
    obtain ⟨atLaunch,prep,flightRun⟩ := (executes_append step _ _ _ _).mp run
    obtain ⟨atTest,test,route⟩ := (executes_append step _ _ _ _).mp prep
    obtain ⟨same,restored⟩ := (bits a atTest).mp test
    subst atTest
    obtain rfl : atLaunch = Clock158.cut (wiring a) s := Trial150.sameEnd route (preRun _ _)
    exact ⟨same,Trial150.sameEnd flightRun (NativeFlight134.execute _)⟩
  · rintro ⟨same,rfl⟩
    exact (executes_append step _ _ _ _).mpr ⟨_,
      (executes_append step _ _ _ _).mpr ⟨_,(bits a s).mpr ⟨same,rfl⟩,preRun _ _⟩,
      NativeFlight134.execute _⟩

theorem functional (wiring : Bool → Bool) (s z : Room) (sender : Bool) (bits : Matched s sender) :
    relation wiring s z ↔ z = arrival (wiring sender) s := by
  constructor
  · rintro ⟨a,go⟩
    obtain ⟨rfl,hit⟩ := (leafIff wiring a sender s z bits).mp go
    exact hit
  · intro reached
    exact ⟨sender,(leafIff wiring sender sender s z bits).mpr ⟨rfl,reached⟩⟩

/-- Trying both positive taps in sequence cannot implement the two enabled alternatives. -/
theorem serialFails (s : Room) (sender a : Bool) (bits : Matched s sender) (z : Room) :
    ¬ Executes step ((target (Gate157.port a)).append (target (Gate157.port (!a)))) s z := by
  intro run
  obtain ⟨m,one,two⟩ := (executes_append step _ _ _ _).mp run
  obtain ⟨rfl,rfl⟩ := (bits a m).mp one
  have absurd := ((bits (!a) z).mp two).1
  cases a <;> contradiction

/-- The matching leaf is admitted as an original word, with its full past.
Both wirings and even the constant wirings satisfy the original carried task. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    HeldGrid138.OriginalRun C hr b 0 ∧ ∃ n : Fin 4, ∀ sender,
      Matched (delivered n sender) sender ∧
      ∀ wiring : Bool → Bool,
        Complete C hr b (fullWord n sender wiring sender) (arrival (wiring sender) (delivered n sender)) := by
  obtain ⟨original,n,offers⟩ := Gate157.named C hc hr b
  refine ⟨original,n,fun sender => ?_⟩
  have bits : Matched (delivered n sender) sender := fun a => (offers sender a).2.2.1
  refine ⟨bits,fun wiring => ?_⟩
  have base := (offers sender sender).1
  have atGate := Trial152.appendPaid C hr b _ _ _ _ base
    ((bits sender _).mpr ⟨rfl,rfl⟩) (Tap150.cost _) base.2.2.1
  exact Clock158.flightReceipt C hr b _ _ _ atGate

end Seeker.Switch158
