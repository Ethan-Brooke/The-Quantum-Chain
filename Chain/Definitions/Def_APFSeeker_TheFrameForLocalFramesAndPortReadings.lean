/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 154
name: APFSeeker_TheFrameForLocalFramesAndPortReadings
title: Frame in the local frames and port readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 154, Frame154.lean and its original source and build records.
statement: Carry the whole execution, both budget guards and the named B06 task through a finite list of local frame changes. The original charge function counts keys.
-/
import Theorems.Thm_APFSeeker_the_trial_statements_for_matched_flights_and_remote_reception
import Theorems.Thm_APFOne_in_the_quarter_turn_one_world_a_way_turned_place_by_place_with_its_links_carries_every_word_at_even_links_it_is_the_one_world_and_the_sign_is_its_even_case

set_option autoImplicit false

open APFPaper1.Continuation APFOne APFOne.Quarter APFPaper6.TurnRule3

open APFOne.OccupiedFlight (charge)

open APFOne.TicksBeforePair (site)

open APFOne.TurnWriter (pairKey writeServe)

open Seeker.Signal152 (before)

open Seeker.Trial150 (launch)

open Seeker.Trial153 (toReceiver)

open Seeker.Route153 (arrival)

open Seeker.Receiver153 (listen)

open Seeker.RemoteCut152 (remoteEnd)

open Seeker.TwoHomes145 (remote extra)

open Seeker.Dispatch (keys)

namespace Seeker.Frame154

abbrev Choices := List (Bool × (V3 → ZMod 4))

/-- Each entry selects one way and an independent quarter-turn label at every site.
These are changes of presentation. They are not fragments of the paid trial. -/
def present {c : Ctx} (gs : Choices) (s : St c) : StQ c :=
  gs.foldr (fun a x => gaugeQO a.1 a.2 x) (evenQO s)

/-- Carry the whole execution, both budget guards and the named B06 task through
a finite list of local frame changes. The original charge function counts keys. -/
def TrialFacts (C : NNReal) (hr : Respects C) (gs : Choices) (b : Bool)
    (w : Trial150.LocalWord) (s : St gTwo) (addresses : Finset (Rec gTwo))
    (amount : Nat) (sites : Set V3) : Prop :=
  Executes stepQO w (present gs (launch b)) (present gs s) ∧
  (InClassQO C gTwo (present gs (launch b)) ⟨gTwo,w⟩ ↔ (amount : NNReal) ≤ cap C gTwo) ∧
  charge w = addresses ∧ (∀ ε, Price086.bill86 ε w = (amount : NNReal)*ε) ∧
  (∀ p ∈ sites, ∀ d ∈ (alignTwo C hr p).carried,
    d.val (Return.cls C ((present gs s).1.1,(present gs s).2)) = true) ∧
  ∀ {j : Ctx} (u : Word Fr gTwo j), InClassQO C gTwo (present gs (launch b)) ⟨j,w.append u⟩ ↔
    (∃ z, Executes stepQO u (present gs s) z) ∧ calibration gTwo (addresses ∪ charge u) ≤ cap C gTwo

end Seeker.Frame154
