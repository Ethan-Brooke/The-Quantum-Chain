/-
APF Foundation Ledger — private research, Seeker 273
name: APFSeeker_the_original_trial_has_one_uniform_positive_choice_at_the_same_whole_price
title: The original serving task admits both actions and only rereading uniformly passes the next contact
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, FieldContinuation, Source241, Witness271 and Contact272.
statement: The original serving task admits both actions and only rereading uniformly passes the next contact. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_only_common_successful_policy_for_the_fifth_contact_selects_rereading
import Theorems.Thm_APFSeeker_an_oracle_can_distinguish_the_trials_only_by_using_a_failed_attempt
import Theorems.Thm_APFSeeker_no_continuation_can_require_remaking_to_complete_the_same_positive_test
import Theorems.Thm_APFSeeker_even_the_failure_oracle_needs_a_contact_outside_the_first_way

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

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory)
    (e : Bool) (t : Tree Bool both) (p : ∀ u, positive t (cut m u)) :
    let x := atGate m e
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧
    InClass C gTwo x sameWord.val ∧ history C hr x Coupling.trial (ready x) keys 3 ∧
    step gTwo gTwo (TurnWriter.writer site) (Match128.six x) (written x) ∧
    cls C (written x) ≠ (alignTwo C hr site).carrier ∧
    history C hr (src m) (matched m e) (ready x) four 4 ∧
    (∀ b, history C hr (src m) (stop m e b) (closed m e b) four 4) ∧
    history C hr (src m) (completed m e false) (reached m e false) (Fork240.five false false) 5 ∧
    (answer t (cut m true) = answer t (cut m false)) ∧
    ((∀ u, InClass C gTwo (src m) ⟨gTwo,completed m u (answer t (cut m u))⟩) ↔
      (∀ u, answer t (cut m u) = false) ∧ 5 ≤ cap C gTwo) := by
  intro x
  obtain ⟨a,b,c,d,k,f,g,h,_,_,ok⟩ := Contact272.named C hc hr m e false
  exact ⟨a,b,c,d,k,f,g,h,fun i => (either C hc hr m e i).2.2,ok (.inl rfl),
    sameAnswer t (paired m) (p true) (p false),uniform C hc hr m t p⟩

end Seeker.Choice273
