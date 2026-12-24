/-
name: APFVoid_ACutOf096AfterTheContactsARuleForAControllerWithAMemoryAndAWordThatSomeHistoryAccepts
title: A cut of 096 after the contacts, a rule for a controller with a memory, and a word that some history accepts
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 052, does the original merge on 096 forget a cancelled pair (Closet void/forget-096), 23 December 2026, 20:22. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: Cut, Rule, route, accepted. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TwoHistoriesThatAgreeOnceVacantVisitsHaveLinedTheirReferencesUp
import Theorems.Thm_APFVoid_One_common_word_on_the_three_paid_keys_hides_every_difference_of_the_finished_histories_or_none_and_with_the_references_lined_up_the_signed_readings_are_the_whole_numbers

set_option autoImplicit false

noncomputable section

namespace Astra.Watch052

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open APFOne.TurnWriter

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W)

open Lone096 (Tap Tape add play done val cell)

open Lone096.Tap

open Divide047 (point atEnd equal)

open Balance046 (together)

open JointReading096 (finalRoom)

open LineWire096 (finish)

open LiveRounds096 (three four)

open Local046 (suffix)

open TwoRouteCounts096 (probe)

open RouteRim096 (diagonal firstLap secondLap)

open TwoWaysGrid (JField tickFirst tickSecond)

open Reopen096 (Live)

open SingleReturn096 (single)

open Sweep096 (back)

open NativeGuard096 (data)

open Flight047 (R S)

open Erase047 (writes)

open Seeker.Cells151 (residual)

open Divide047 (profile)

open APFB01 (PhysicalState)

open RouteRim096 (Rim level)

open Common048 (drift)

/-- At entry to the continuation, the actual field and price, and the two
    continuation laws proved for the original runs. -/
structure Cut (x : Tape → W) : Prop where
  reached : ∀ p, ∃ s, Executes step (x p) source s ∧ s.1=(finalRoom (p.map cell)).1
  fee : ∀ p, charge (x p)=keys
  same : ∀ p q, point 1 (x p)=point 1 (x q)
  wipe : ∀ p q (w : W), charge w ⊆ keys → writes w → ∀ C,
    point C ((x p).append w)=point C ((x q).append w)

/-- Allow even the entire admission profile for every decision. Internal
    state may remember everything since the cut, including earlier actions. -/
abbrev Rule (M : Type) := M → PhysicalState (profile 1) → M × W

def route {M : Type} (choose : Rule M) (start : M) (u : W) : ℕ → M × W
  | 0 => (start,.nil gTwo)
  | n+1 =>
    let r := route choose start u n
    let a := choose r.1 (point 1 (u.append r.2))
    (a.1,r.2.append a.2)

variable {x : Tape → W}

def accepted (x : Tape → W) (w : W) :=
  ∃ p, InClass 1 gTwo source ⟨gTwo,(x p).append w⟩

end Astra.Watch052
