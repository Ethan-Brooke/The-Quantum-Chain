/-
APF Foundation Ledger — private research, Seeker 316
name: APFSeeker_the_certain_control_fixes_sequential_readings_even_where_the_first_stage_has_smaller_weight
title: Readings on all paid inputs follow from the control without a product or symmetry premise
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, Seeker 313 to 315 and master 0efac2a.
statement: Readings on all paid inputs follow from the control without a product or symmetry premise. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_fixed_assignment_exists_and_every_short_control_check_has_an_exact_converse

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

theorem everyInput (hc : 1 ≤ C) (p : paid C hr x w s)
    {n k : ℕ} {F : Mx 2 → Mx 2} (h : checks C x w s n k F)
    (q : paid C hr y v z) (go : 0 < chance z (screen s)) :
    let b := landed s n z
    paid C hr y (v.append (stageWord s n)) b ∧
    ∀ A, valid A → chance z (F A) = chance z (screen s) * chance b A := by
  obtain ⟨paid0,a⟩ := stagePaid hc q s n go
  have c := turnPaid (turnPaid p 0) 0
  have open0 : 0 < chance (opposite s) (screen s) := by rw [one p]; norm_num
  obtain ⟨b0,b⟩ := stagePaid hc c s n open0
  refine ⟨paid0,?_⟩
  intro A d
  rw [fixedTable hc p h d,score]
  have e : chance (atControl s n) A = chance (landed s n z) A := alignedRead hc b0 b a d
  rw [e]

theorem whenCertain (hc : 1 ≤ C) (p : paid C hr x w s)
    {n k : ℕ} {F : Mx 2 → Mx 2} (h : checks C x w s n k F)
    (q : paid C hr y v z) (sure : chance z (screen s) = 1) :
    let b := landed s n z
    paid C hr y (v.append (stageWord s n)) b ∧
    ∀ m : OccMs 2, ∀ i, chance z (F (m.2.1 i).1) =
      (occupantFragment 2).weight (received b) (m.2.1 i) := by
  obtain ⟨g,d⟩ := everyInput hc p h q (by rw [sure]; norm_num)
  refine ⟨g,?_⟩
  intro m i
  rw [d _ (actual (m.2.1 i) rfl),sure,one_mul,identifies]

theorem calibratedTable (hc : 1 ≤ C) (p : paid C hr x w s)
    {n k : ℕ} {F : Mx 2 → Mx 2} (h : checks C x w s n k F)
    (match0 : alignedAt n (opposite s)) {A : Mx 2} (a : valid A) :
    F A = screen s * A * screen s := by
  have q := turnPaid (turnPaid p 0) 0
  have go : 0 < chance (opposite s) (screen s) := by rw [one p]; norm_num
  rw [fixedTable hc p h a]
  exact (conditionalRead hc q match0 (target p).symm go a).2.1.symm

end Seeker.Certain316
