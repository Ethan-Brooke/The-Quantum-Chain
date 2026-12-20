/-
APF Foundation Ledger — private research, Seeker 316
name: APFSeeker_the_certain_operation_preserves_all_two_ring_scores_but_changes_a_paid_future_at_cell_seventeen
title: The calibrated operation keeps every effect reading while a paid interior test changes its answer
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, Seeker 313 to 315 and master 0efac2a.
statement: The calibrated operation keeps every effect reading while a paid interior test changes its answer. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_certain_control_and_the_three_blocked_experiments_use_only_the_original_prefix_keys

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

theorem outerSign (m : ℕ) (z : Room) :
    signAt (resetTo m z) 1 = signAt z 0 := by
  induction m with
  | zero =>
    rw [resetTo]
    unfold signAt
    rw [(copied z).2.1 1]
  | succ m ih => rw [resetTo,signOther _ 0 1 (by decide),ih]

theorem cell17 (s : Room) : value (s.2.2 17) = (signAt s 1).2 := rfl

theorem change (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) :
    let t := after 0 s
    let c := opposite t
    let d := atControl t 3
    let u := controlWord (w.append (nativeWord 0))
    let v0 := controlEnd (w.append (nativeWord 0)) t 3
    paid C hr x u c ∧ chance c (screen t) = 1 ∧ paid C hr x v0 d ∧
    (∀ A, valid A → chance d A = chance c A) ∧
    (¬ remaining C x u ⟨gTwo,cellTest90 17⟩) ∧
    (∃ z, Persistence307.paid C hr x (v0.append (cellTest90 17)) z) ∧
    remaining C x u ≠ remaining C x v0 := by
  intro t c d u v0
  have j := turnPaid p 0
  have data := controls hc j 3 1
  have q : paid C hr x u c := data.1
  have unit : chance c (screen t) = 1 := data.2.1
  have g : paid C hr x v0 d := data.2.2.1
  have pos : 0 < chance c (screen t) := by rw [unit]; norm_num
  have ref : alignedAt 3 c := (reference p (l.trans r.symm) 3).2
  have a : signAt c 1 = (false,false) := by
    unfold c opposite t
    rw [signOther _ 0 1 (by decide),signOther _ 0 1 (by decide),signOther _ 0 1 (by decide),r]
  have b : signAt c 0 = (false,true) := by
    rw [ref,a]
    rfl
  have e : context89 (result t c).2 = context89 c.2 :=
    (success hc q t ((native hc q t).mpr pos)).2.1
  have old : ¬ remaining C x u ⟨gTwo,cellTest90 17⟩ := by
    intro h
    have off := (atCut q.1 q.2.1 (by rw [q.2.2.2.1]) 17).1.mp h
    exact Bool.false_ne_true ((congrArg Prod.snd a).symm.trans ((cell17 c).symm.trans off))
  have on0 : value (d.2.2 17) = true := by
    rw [cell17]
    unfold d atControl landed
    rw [outerSign]
    unfold signAt
    rw [e]
    exact congrArg Prod.snd b
  obtain ⟨z,proof⟩ := probePaid hc g 17 on0
  refine ⟨q,unit,g,fun _ valid0 =>
    (conditionalRead hc q ref (target j).symm pos valid0).1,old,⟨z,proof⟩,?_⟩
  intro same
  exact old ((Iff.of_eq (congrFun same ⟨gTwo,cellTest90 17⟩)).mpr proof.2.1)

end Seeker.Certain316
