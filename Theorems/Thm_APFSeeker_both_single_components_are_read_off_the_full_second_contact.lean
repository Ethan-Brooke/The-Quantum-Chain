/-
APF Foundation Ledger — private research, Seeker 273
name: APFSeeker_both_single_components_are_read_off_the_full_second_contact
title: Both successful single contributions are diagonal readings of the complete second contact
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, FieldContinuation, Source241, Witness271 and Contact272.
statement: Both successful single contributions are diagonal readings of the complete second contact. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_second_make_leaves_only_two_possible_locations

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

open Seeker.Fork240 (mix)
open TwoWaysGrid (madeFirstF madeSecondF)

theorem corners (r : RingTest.D) (mode : Bool) :
    let F := mix (outputField (back (inlet r false)))
    let G := mix (outputField (back (inlet r (!mode))))
    ∃ t : Bool, ∀ s : Bool, view 1 ((if t then 1 else -1) * phase 0 (pos s) (pos false))
      (TwoWays.gainSecond false (F (pos s) (pos false))) =
      view 2 0 (TwoWays.gainSecond false
        (if mode then madeFirstF (pos false) false G (pos s) (pos false)
         else G (pos s) (pos false))) := by
  dsimp only [outputField]
  simp only [Bool.forall_bool, madeFirstF, if_true,
    if_neg (show pos true ≠ pos false by decide),
    (Fork240.mixedLaw _ _ _ _).2.2.2,(Fork240.mixedLaw _ _ _ _).2.1]
  rcases r with ⟨u,v⟩
  cases u <;> cases v <;> cases mode <;> decide +kernel

theorem projected (r : RingTest.D) (mode : Bool) :
    let F := mix (outputField (back (inlet r false)))
    let G := mix (outputField (back (inlet r (!mode))))
    ∃ b : ℤ, scan 1 b 0 (madeSecondF (pos false) false F) =
      scan 2 0 0 (madeSecondF (pos false) false
        (if mode then madeFirstF (pos false) false G else G)) := by
  intro F G
  obtain ⟨t,h⟩ := corners r mode
  exact ⟨_,twoPlaces F G _ _ _ _ _ _ _ _ rfl rfl (if t then 1 else -1) mode h⟩

end Seeker.Choice273
