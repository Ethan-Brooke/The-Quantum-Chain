/-
APF Foundation Ledger — private research, Seeker 316
name: APFSeeker_every_consistent_assignment_for_the_actual_two_stage_trial_gives_two_equal_matrices
title: The pass 315 certainty premise and both quarter weights follow from the three blocked controls
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, Seeker 313 to 315 and master 0efac2a.
statement: The pass 315 certainty premise and both quarter weights follow from the three blocked controls. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_certain_control_fixes_sequential_readings_even_where_the_first_stage_has_smaller_weight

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

theorem quarters (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) {F : Mx 2 → Mx 2}
    (h : checks C x (w.append (nativeWord 0)) (after 0 s) 3 1 F) :
    let t := after 0 s
    let Q := screen t
    let D := screen s
    let c := opposite t
    let b := atControl t 3
    (∀ A, valid A → chance c (F A) = chance b A) ∧
    F (1-D) = (1/2 : ℝ) • Q ∧ F D = F (1-D) ∧
    chance c (F D) = 1/2 ∧ chance c (F (1-D)) = 1/2 ∧
    chance s (1-Q) = 1/2 ∧ chance s (F D) = 1/4 ∧ chance s (F (1-D)) = 1/4 := by
  intro t Q D c b
  have j := turnPaid p 0
  have d : valid D := flipValid (rayData (received s)).2.2.1
  have ref : alignedAt 3 c := (reference p (l.trans r.symm) 3).2
  obtain ⟨a,u,_⟩ := matrices hc p l r
  have i : F (1-D) = (1/2 : ℝ) • Q := (calibratedTable hc j h ref (flipValid d)).trans a
  have k : F D = (1/2 : ℝ) • Q := (calibratedTable hc j h ref d).trans u
  have v0 : chance c Q = 1 := one j
  have half : chance s Q = 1/2 := (signature hc p l r).1
  refine ⟨fun _ e => fixedAtControl hc j h e,i,k.trans i.symm,?_⟩
  have lin (r0 : Room) : chance r0 ((1/2 : ℝ) • Q) = 1/2 * chance r0 Q := by
    rw [← halved,map_smul,smul_eq_mul,halved]
  have g : chance s (1-Q) = 1/2 := by
    rw [← halved,map_sub,sizeOne,halved,half]
    norm_num
  rw [i,k,lin,lin,v0,half,g]
  norm_num

end Seeker.Certain316
