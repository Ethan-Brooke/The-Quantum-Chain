/-
APF Foundation Ledger — private research, Seeker 227
name: APFSeeker_the_two_six_tick_tube_returns_restore_the_singlet_before_the_last_pair_projection
title: The full local joint has the identical nonzero singlet gain even before the last make
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 562 target 1, Tube038 and the original sameWord.
statement: The full local joint has the identical nonzero singlet gain even before the last make. Initial tables and word choices are supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheCommonTubeReturnFromBothProducts

set_option autoImplicit false

namespace Seeker.Return227

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.FirstPairRecord (start rawJoint target)
open APFOne.TicksBeforePair (site)
open APFOne.TurnWriter (writer writeServe)
open Seeker.Pair083 (named83)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Price086 (bill86)
open Seeker.Coupling (trial motion cutQ twiceQ)
open Seeker.Derivation (sameWord)
open Seeker.Tube038 (seat T)
open APFPaper6.TwoWaysGrid (JField zeroJ gainPair onlyAtJ tiedAt)
open APFPaper6.TwoWays (Joint2 singlet)
open APFSib.Links (tickFirstThrough tickSecondThrough)

open Seeker.Native142 (slice next sliceTick)

theorem firstReturn : (fun q => firstField site q) =
    (fun q => if q = site then middle else zeroJ) := by
  let startColumn := fun (p : V3) => if p = site then singlet else zeroJ
  let threeOn := fun v => next T 0 (next T 2 (next T 1 v))
  have init : tiedAt site = slice startColumn := by
    funext p q
    by_cases e : q = site <;> simp [tiedAt,onlyAtJ,slice,startColumn,e]
  have leg (v : V3 → Joint2) : lap (slice v) = slice (threeOn v) := by
    unfold lap threeOn
    rw [sliceTick,sliceTick,sliceTick]
  have atHome : threeOn (threeOn startColumn) site = middle := by unfold threeOn startColumn; decide +kernel
  unfold firstField
  rw [init,leg,leg]
  funext q
  simp only [slice,atHome]

theorem secondDepends (F G : JField) (e : ∀ q, F site q = G site q) (i : Fin 3) :
    ∀ q, tickSecondThrough i (T i) F site q = tickSecondThrough i (T i) G site q := by
  intro q
  simp only [tickSecondThrough,e]

theorem atHome : twiceQ T firstField site site = recovered := by
  let H := onlyAtJ site site middle
  have row : ∀ q, firstField site q = H site q := by
    intro q
    simpa [H,onlyAtJ] using congrFun firstReturn q
  have leg (F G : JField) (e : ∀ q, F site q = G site q) :
      ∀ q, Coupling.passage T F site q = Coupling.passage T G site q :=
    secondDepends _ _ (secondDepends _ _ (secondDepends F G e 1) 2) 0
  have matchRow := leg _ _ (leg _ _ row) site
  have calcHome : twiceQ T (onlyAtJ site site middle) site site = recovered := by decide +kernel
  exact matchRow.trans calcHome

theorem live : gain ≠ (0,0) ∧ recovered ≠ zeroJ ∧ gainPair false recovered = recovered := by
  decide +kernel

theorem originalAlone (b : Bool) :
    gainPair false (twiceQ T (onlyAtJ site site (rawJoint b)) site site) =
    if b then (⟨0,0,-4,-4⟩,⟨0,4,0,0⟩) else (⟨0,0,0,0⟩,⟨0,4,0,0⟩) := by
  cases b <;> decide +kernel

end Seeker.Return227
