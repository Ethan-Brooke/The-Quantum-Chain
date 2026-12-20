/-
APF Foundation Ledger — private research, Seeker 272
name: APFSeeker_all_first_way_contacts_and_the_original_pair_writer_preserve_the_comparison
title: First way filters at all clocks and the original pair make preserve the comparison
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Before117, Source241, Remainder269 and Witness271.
statement: First way filters at all clocks and the original pair make preserve the comparison. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_mixed_second_way_slice_vanishes_exactly_when_the_original_slice_vanishes

set_option autoImplicit false

namespace Seeker.Contact272

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond swapJ gainPair)
open APFPaper6.MarkGrid (tickField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Return (satisfies cls)
open Seeker.Before117 (mirror spin reflectAt reflectTick)
open Seeker.Source241 (written)
open Seeker.Fork240 (ready history)
open Seeker.Arrival255 (src)
open Seeker.Past245 (W)
open Seeker.Witness271 (four five slot atGate matched)

theorem madeFirst (a : Fin 3) (F : JField) (p : V3) (s : Bool) :
    TwoWaysGrid.madeFirstF p s (mix a F) =
    mix a (TwoWaysGrid.madeFirstF p s F) := by
  funext u v
  by_cases e : u = p <;> cases s <;> fin_cases a <;>
    simp [TwoWaysGrid.madeFirstF,e,TwoWays.gainFirst,mix,blend,reflectAt,spin,plusI,zeroJ]

theorem homeOpen (F : JField) :
    TwoWaysGrid.pairOpen false (mix 0 F site site) ↔
    TwoWaysGrid.pairOpen false (F site site) := by
  change (gainPair false (mix 0 F site site) ≠ zeroJ) ↔ _
  unfold TwoWaysGrid.pairOpen
  have m : mirror site = site := rfl
  simp [gainPair,mix,blend,reflectAt,m,spin,plusI,zeroJ]
  omega

theorem remade (F : JField) :
    TwoWaysGrid.madePairF site false (mix 0 F) =
    mix 0 (TwoWaysGrid.madePairF site false F) := by
  funext p q
  have mir : mirror q = site ↔ q = site := by simp [mirror,site,V3.ext_iff]
  have atHome : mirror site = site := rfl
  by_cases h : p = site ∧ q = site <;>
    simp [TwoWaysGrid.madePairF,onlyAtJ,mix,blend,plusI,reflectAt,mir,atHome,spin,gainPair,h,zeroJ]

end Seeker.Contact272
