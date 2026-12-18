/-
APF Foundation Ledger — private research, Seeker 254
name: APFSeeker_TheClockAndTheIncomingSign
title: The held clock and source sign before the first write
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200, Contact249, Ancestry250, Side251 Reference252, Origins253 and Sib Counting.
statement: The held clock and source sign before the first write. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_a_preserved_first_ring_suffices_exactly_when_the_held_sources_encode_the_incoming_sign
import Theorems.Thm_APFOccupant_E4s_outputs_are_a_two_stage_Mobius_counter_one_output_per_knock_and_the_heading_turn_is_no_one_ring_step_three_shears_give_it_only_through_states_not_holds
import Theorems.Thm_APFSib_the_run_of_knocks_is_the_twisted_double_cover_of_the_clocks_cycle_once_round_the_hidden_bit_comes_back_crossed_and_no_choice_of_it_over_the_clock_is_kept

set_option autoImplicit false

namespace Seeker.Source254

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.RingTest (D readD rev J)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open Seeker.Fork240 (factors ready history)
open Seeker.Source241 (reaches)
open Seeker.Raw243 (native reset)
open Seeker.Past245
open Seeker.Loader244 (inlet)
open Seeker.Knock132 (nativeWord after)
open APFSib.JointSheets
open Seeker.Sheet222 (joint eqSign)
open Seeker.Test231 (twice testWord checked finish)
open Seeker.Homes223 (toJ toN)
open Seeker.Read246
open APFTwoG.TwoWays (firstOpen jcmul)
open LawsOfForm APFOccupant.AnyRings APFOccupant.RingWords
open APFMark.Inside (Wire twoModulators runWire drawCell readsCell firstOf secondOf signZ)

open Seeker.Timing247
open Seeker.Source242 (partner everyWord fragment)
open APFOne.FieldContinuation (Tree)

open Seeker.Origin248 (bottom entrance)
open Seeker.Raw243 (headings)
open Seeker.Knock132 (heldAfter nativeRuns nativeCost)
open Seeker.Source241 (actualTurn opposed alive)
open Seeker.Five097 (canonical97)

open Seeker.Contact249
open Seeker.Origin248 (earlierSign turns counts)
open APFPaper6.TwoWaysGrid (JField)
open Seeker.Ancestry250
open APFOccupant.RingWordsSpread (RMove)
open APFSib.K2OnTallies (sMove sRun)
open APFOccupant APFSib.FormInSteps
open Seeker.Side251 (reading rawPair nativeRound)
open APFMark.Inside (modulator knockIn cellIn ringWireIn feedBack)
open APFMark.Wired (a_knock_of_the_first_place_is_a_knock_of_its_part_and_leaves_the_other_part)
open Seeker.Reference252 (saved localRing contactReadings named252)
open APFMark.Inside (knockFirstWire knockSecondWire)
open Seeker.Origins253
open APFOne.FieldContinuation (answer terminal)
open APFSib.Counting

def ride (n : ℕ) (s : Room) : Room := (nextBoth^[n]) s

def dial (p : D) : Bool := xor p.1 p.2

def along (s : Room) (n : ℕ) : D := (view (ride n s)).1

def sameOrbit (x y : Room) : Prop :=
  ∃ k : ℕ, k < 4 ∧ (turnField^[k]) x.1.2 = y.1.2

def observable {g : Ctx} (x y : St g) : Prop :=
  x.1.1 = y.1.1 ∧ reflects x y ∧
  ∀ {d : Ctx} (w : Word Fr g d), (∃ s, Executes step w x s) ↔ ∃ t, Executes step w y t

def selects (C : NNReal) (hr : Respects C) (P : Room → Prop) (t : Tree W gTwo) : Prop :=
  ∀ x, P x → bothRun C hr x (FieldContinuation.answer t x)

def fromOne (C : NNReal) (hr : Respects C) (x y : Room) : Prop :=
  ∃ z : Room, ∃ i j : Bool, x = cutAt x.2 i ∧ y = cutAt y.2 j ∧
    reachable C hr z x.2 i ∧ reachable C hr z y.2 j

end Seeker.Source254
