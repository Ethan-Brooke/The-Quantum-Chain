/-
APF Foundation Ledger — private research, Seeker 273
name: APFSeeker_a_word_running_on_the_selected_diagonal_runs_on_the_full_field
title: Every finite word successful on the component remains successful on the full field
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, FieldContinuation, Source241, Witness271 and Contact272.
statement: Every finite word successful on the component remains successful on the full field. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_diagonal_relation_transports_every_successful_fragment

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

theorem follow {g h : Ctx} (w : Word Fr g h) {x y : St g} {v : St h}
    (r : shadow x y) (a : Executes step w y v) :
    ∃ u, Executes step w x u ∧ shadow u v := by
  induction w with
  | nil =>
    subst v
    exact ⟨_,rfl,r⟩
  | cons f w ih =>
    obtain ⟨_,⟨ok,rfl⟩,t⟩ := a
    obtain ⟨p,q⟩ := one f _ _ r ok
    obtain ⟨u,i,j⟩ := ih q t
    exact ⟨u,⟨_,⟨p,rfl⟩,i⟩,j⟩

theorem closing {x y : St both} (r : shadow x y) :
    shadow (endRoom x) (endRoom y) := by
  obtain ⟨z,e,t⟩ := follow close r (finish y).1
  have eq : z = endRoom x :=
    (Pair083.reached83 _ e).symm.trans (Pair083.reached83 _ (finish x).1)
  exact eq ▸ t

end Seeker.Choice273
