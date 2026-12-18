/-
APF Foundation Ledger — private research, Seeker 273
name: APFSeeker_TheReachedChoiceAndCompletedObservations
title: Completed observations and the choice at the existing first address
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, FieldContinuation, Source241, Witness271 and Contact272.
statement: Completed observations and the choice at the existing first address. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_service_and_both_receiver_choices_have_the_exact_five_key_threshold

set_option autoImplicit false

namespace Seeker.Choice273

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond swapJ gainPair)
open APFPaper6.MarkGrid (tickField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Return (satisfies cls)
open APFOne.FieldContinuation (Tree answer terminal)
open Seeker.Source241 (written)
open Seeker.Fork240 (ready history)
open Seeker.Arrival255 (src)
open Seeker.Past245 (W)
open Seeker.Witness271 (four five slot atGate matched)
open Seeker.Fork240 (hops joined both endRoom finish close takeSide after first singleTest
  test readBoth entry check pos keeps readIff firstRun keptTask notPair freeHops)
open Seeker.Witness271 (back inlet serves bothOrders)
open Seeker.Home263 (outputField)
open Seeker.Raw267 (reference)
open Seeker.Contact272 (completed reached front atFirst atSecond checkTwo contacts firstDone)

/-- A predicate on the executed branch only. Each attempt must be admitted.
It makes no promise of an implementation of an arbitrary tree or a free failed test. -/
def positive {A : Type} {g : Ctx} (t : Tree A g) (x : St g) : Prop :=
  match t with
  | .leaf _ => True
  | .look test yes no =>
    if test (SignInputs.listed x) then positive yes x else positive no x
  | .attempt C w yes _ => InClass C _ x ⟨_,w⟩ ∧ positive yes (terminal w x)

def agree {g : Ctx} (x y : St g) : Prop := x.1.1 = y.1.1 ∧ x.2 = y.2

noncomputable def cut (m : Memory) (e : Bool) : St both :=
  joined (ready (atGate m e))

noncomputable def stop (m : Memory) (e again : Bool) : W :=
  (matched m e).append ((hops.append (front again)).append close)

noncomputable def closed (m : Memory) (e again : Bool) : Room :=
  endRoom (atFirst (cut m e) again)

/-- The negative branch here belongs to the policy evaluator. -/
def oracle (C : NNReal) : Tree Bool both :=
  .attempt C (checkTwo true) (.leaf true) (.leaf false)

end Seeker.Choice273
