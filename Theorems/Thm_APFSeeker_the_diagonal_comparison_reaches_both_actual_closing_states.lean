/-
APF Foundation Ledger — private research, Seeker 273
name: APFSeeker_the_diagonal_comparison_reaches_both_actual_closing_states
title: The two actual single contributions stay diagonal readings through closure
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, FieldContinuation, Source241, Witness271 and Contact272.
statement: The two actual single contributions stay diagonal readings through closure. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_a_word_running_on_the_selected_diagonal_runs_on_the_full_field
import Theorems.Thm_APFSeeker_both_single_components_are_read_off_the_full_second_contact
import Theorems.Thm_APFSeeker_the_two_actual_service_inputs_agree_at_the_receiving_gate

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

open TwoWaysGrid (madeFirstF madeSecondF)

theorem forAny (x y : St both) (r : RingTest.D) (mode : Bool)
    (h : agree x y) (k : agree (atFirst y mode) y)
    (f : x.1.2 = Fork240.mix (outputField (back (inlet r false))))
    (g : y.1.2 = Fork240.mix (outputField (back (inlet r (!mode))))) :
    shadow (atSecond x false) (atSecond y mode) := by
  have bk : (atFirst x false).1.1 = (atFirst y mode).1.1 := h.1.trans k.1.symm
  obtain ⟨b,p⟩ := projected r mode
  refine ⟨⟨congrArg (fun (u : TiedGrid.Rc → Bool) =>
    Function.update u (entry false false) true) bk,h.2.trans k.2.symm⟩,b,0,?_⟩
  rw [← f,← g] at p
  cases mode <;> exact p

theorem atContact (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (mode : Bool) :
    shadow (atSecond (cut m false) false) (atSecond (cut m (!mode)) mode) := by
  have field (e : Bool) :
      (cut m e).1.2 = Fork240.mix (outputField (back (inlet (reference m) e))) := by
    obtain ⟨_,_,_,_,out⟩ := serves C hc hr m e
    exact congrArg Fork240.mix out
  refine forAny _ _ (reference m) mode ?_ (either C hc hr m (!mode) mode).2.1
    (field false) (field (!mode))
  cases mode
  · exact ⟨(paired m).1.symm,(paired m).2.symm⟩
  · exact ⟨rfl,rfl⟩

theorem onArrival (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (mode : Bool) :
    shadow (reached m false false) (reached m (!mode) mode) :=
  closing (atContact C hc hr m mode)

end Seeker.Choice273
