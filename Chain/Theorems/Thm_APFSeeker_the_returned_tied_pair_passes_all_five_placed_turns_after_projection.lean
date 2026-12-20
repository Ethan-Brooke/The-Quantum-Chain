/-
APF Foundation Ledger — private research, Seeker 270
name: APFSeeker_the_returned_tied_pair_passes_all_five_placed_turns_after_projection
title: The same five placed turns preserve the localized tied output with the integer lift factors
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on instrument accounting, original APFOne, Raw267, Balance268, Seeker 269 and Sib 594.
statement: The same five placed turns preserve the localized tied output with the integer lift factors. Supplied original world and source. The timing is chosen.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheRealBilinearReadingOfTwoPlacedFramesOnTheOriginalField

set_option autoImplicit false

namespace Seeker.Persistence270

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 jadd cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond gainPair swapJ)
open APFOne.CornerScalar (joint field num state)
open APFOne.WriterBoundary (addField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.Fork240 (history ready)
open Seeker.Source241 (written)
open Seeker.Arrival255 (src)
open Seeker.Home263 (start)
open Seeker.Order264 (cornerPath)
open Seeker.Return (satisfies cls)
open APFOne.LoadedInlet (fly)
open APFPaper6.TwoWaysGrid (gainPair)
open Seeker.Home263 (home)
open Seeker.Match128 (six)
open Seeker.Reference252 (localRing current unturned)
open Seeker.Contact249 (output headRead)
open Seeker.Origin248 (entrance)
open Seeker.RingTest (D J)

open Seeker.Raw267 (arrival here incoming reference rows)
open Seeker.FieldLap130 (afterLap lap)
open Seeker.Order264 (toCorner meet)

open APFSib.WorldTurned
open APFSib.BreakingTheBand (otherHalfTurn)
open APFSib.Exclusion (headTurn)

theorem sitePass (R : Pos3 → Pos3) (L : Num4 → Num4) (k a b : ℤ)
    (fix : ∀ p, atPlace (R p) = site ↔ atPlace p = site)
    (law : ∀ f g, evalPair (tied a b) (L f) (L g) = k * evalPair (tied a b) f g) :
    factor (onlyAtJ site site (tied a b)) (copyTurn R L) k := by
  rintro ⟨p,f⟩ ⟨q,g⟩
  simp only [amp,copyTurn,onlyAtJ,fix]
  split
  · exact law _ _
  · simp [evalPair,evalRow,zeroJ]

theorem tiedPass (a b : ℤ) : passes (onlyAtJ site site (tied a b)) := by
  refine ⟨sitePass rotX halfTurnX 1 a b ?_ ?_,sitePass rotY headTurn 1 a b ?_ ?_,
    sitePass rotZ otherHalfTurn 1 a b ?_ ?_,sitePass rotQuarter quarterTurn 2 a b ?_ ?_,
    sitePass rotThird thirdTurn 4 a b ?_ ?_⟩
  all_goals
    first
    | solve | intro p; simp only [rotX,rotY,rotZ,rotQuarter,rotThird,atPlace,site,V3.mk.injEq,neg_eq_zero,and_assoc,and_left_comm,and_comm]
    | intro f g; simp only [tied,evalPair,evalRow,halfTurnX,headTurn,otherHalfTurn,quarterTurn,thirdTurn]; ring

theorem retained (m : Memory) (e : Bool) :
    passes (written (start m true e)).1.2 ∧
    (written (start m true e)).1.2 site site ≠ zeroJ := by
  rw [Raw267.actualWrite]
  let j := gainPair false (arrival (reference m) true)
  have neg : swapJ j = joint (-1,0) j := (Raw267.projected (reference m) true).2.2.1.mpr rfl
  have a := congrArg (fun x : Joint2 => x.1.y) neg
  have b := congrArg (fun x : Joint2 => x.1.z) neg
  change j.2.r = _ at a
  change j.2.x = _ at b
  simp only [joint,num,cmul,neg_one_mul,zero_mul,sub_zero,add_zero] at a b
  have form : j = tied j.1.y j.1.z := by
    apply Prod.ext
    · rfl
    · exact Num4.ext a b rfl rfl
  refine ⟨?_,?_⟩
  · change passes (onlyAtJ site site j)
    exact (congrArg (fun z => passes (onlyAtJ site site z)) form).mpr (tiedPass _ _)
  · rw [onlyAtJ,if_pos ⟨rfl,rfl⟩]
    exact (Raw267.projected (reference m) true).1

end Seeker.Persistence270
