/-
APF Foundation Ledger — private research, Seeker 273
name: APFSeeker_the_second_make_leaves_only_two_possible_locations
title: The second contact leaves at most two locations in the first coordinate
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, FieldContinuation, Source241, Witness271 and Contact272.
statement: The second contact leaves at most two locations in the first coordinate. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_single_and_joint_makes_preserve_the_diagonal_reading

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

open Seeker.Fork240 (mix seed)
open TwoWaysGrid (madeFirstF madeSecondF)
open MarkGrid (behind ahead)

theorem away (a b c d : ℤ) (p : V3) (u : p ≠ pos true) (v : p ≠ pos false) :
    mix (seed a b c d) p (pos false) = zeroJ := by
  have l : behind 1 p ≠ site := by
    simp [behind,site,V3.ext_iff]
    simp [pos,V3.ext_iff] at u
    omega
  have r : ahead 1 p ≠ site := by
    simp [ahead,site,V3.ext_iff]
    simp [pos,V3.ext_iff] at v
    omega
  simp [mix,Fork240.split,tickFirst,tickSecond,swapJ,tickField,
    MarkWorld.relay,seed,onlyAtJ,l,r,zeroJ]

theorem twoPlaces (F G : JField) (a b c d i j k l : ℤ)
    (f : F = mix (seed a b c d)) (g : G = mix (seed i j k l))
    (n : ℤ) (mode : Bool)
    (two : ∀ s, view 1 (n * phase 0 (pos s) (pos false))
      (TwoWays.gainSecond false (F (pos s) (pos false))) =
      view 2 0 (TwoWays.gainSecond false
        (if mode then madeFirstF (pos false) false G (pos s) (pos false)
         else G (pos s) (pos false)))) :
    scan 1 n 0 (madeSecondF (pos false) false F) =
      scan 2 0 0 (madeSecondF (pos false) false
        (if mode then madeFirstF (pos false) false G else G)) := by
  funext p q
  by_cases h : q = pos false
  · subst q
    simp only [scan,madeSecondF,if_true,zero_mul]
    by_cases u : p = pos true
    · subst p
      cases mode <;> exact two true
    by_cases v : p = pos false
    · subst p
      cases mode <;> exact two false
    cases mode <;> simp [f,g,madeFirstF,v,away _ _ _ _ _ u v,
      TwoWays.gainSecond,MarkWorld.partOn,zeroJ,view,line]
  · simp only [scan,madeSecondF,if_neg h,emptyView]

end Seeker.Choice273
