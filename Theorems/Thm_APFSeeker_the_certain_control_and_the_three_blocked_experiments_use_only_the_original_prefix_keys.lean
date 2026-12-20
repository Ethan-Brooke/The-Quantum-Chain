/-
APF Foundation Ledger — private research, Seeker 316
name: APFSeeker_the_certain_control_and_the_three_blocked_experiments_use_only_the_original_prefix_keys
title: The first branch is certain at its opposite input and its output blocks its own dark detector
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, Seeker 313 to 315 and master 0efac2a.
statement: The first branch is certain at its opposite input and its output blocks its own dark detector. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheCompleteHistoryReadingAtACertainReceiverCut

set_option autoImplicit false

namespace Seeker.Certain316
open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)

open APFSib.JointSheets Seeker.Knock132

open Seeker.Sheet222
open Seeker.Self232
open Seeker.Keep233
open Seeker.Families090 (cellTest90 cellTestRuns90 cellTestKeys90)

open Seeker.Reuse116 (remaining)
open APFSib.OriginalResidual (residual one_residual_stays_one_after_any_further_word)
open APFSib.TheFarEndOnTallies APFSib.K2OnTallies APFOccupant.RingWordsSpread Matrix
open APFSib.K2Readout (state)
open APFOccupant.RingWords (toCN)
open scoped ComplexOrder

open Seeker.Prediction312 APFSib.TheFarEndAtTheEnds
open APFMark.Inside (signZ drawCell)

open Seeker.Odds313

open Seeker.Refine314

open Seeker.Serial315

variable {C : NNReal} {hr : Respects C} {x s y z : Room} {w v : Offer}

theorem one (p : paid C hr x w s) : chance (opposite s) (screen s) = 1 := by
  rw [← target p,← halved]
  exact (rayData (received (opposite s))).2.2.2

theorem zero (s : Room) : chance s (screen s) = 0 :=
  (halved s _).symm.trans (compatible (received s)).2

theorem darkAfter (hc : 1 ≤ C) (p : paid C hr x w s) :
    ¬ remaining C x w ⟨gTwo,ask s⟩ := by
  intro h
  exact lt_irrefl 0 (show (0:ℝ) < 0 by simpa only [zero s] using (native hc p s).mp h)

theorem controls (hc : 1 ≤ C) (p : paid C hr x w s) (n k : ℕ) :
    let c := opposite s
    let d := atControl s n
    let u := controlWord w
    let v0 := controlEnd w s n
    paid C hr x u c ∧ chance c (screen s) = 1 ∧
    paid C hr x v0 d ∧ Executes step (stageWord s n) c d ∧
    ¬ remaining C x w ⟨gTwo,stageWord s n⟩ ∧
    ¬ remaining C x u ⟨gTwo,stageWord c k⟩ ∧
    ¬ remaining C x v0 ⟨gTwo,ask d⟩ := by
  intro c d u v0
  have q : paid C hr x u c := turnPaid (turnPaid p 0) 0
  have live0 : 0 < chance c (screen s) := by unfold c; rw [one p]; norm_num
  have h : paid C hr x v0 d := (stagePaid hc q s n live0).1
  obtain ⟨a,b,g⟩ := (executes_append step u (stageWord s n) ..).mp h.1
  rw [uniqueEnd u b q.1] at g
  exact ⟨q,one p,h,g,shuts hc p n,shuts hc q k,darkAfter hc h⟩

end Seeker.Certain316
