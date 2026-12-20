/-
APF Foundation Ledger — private research, Seeker 313
name: APFSeeker_the_relative_direction_detector_preserves_the_whole_task_and_returns_the_three_key_receipt
title: Every successful relative direction test preserves the full original task and the complete three-key union
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, master 35114ec.
statement: Every successful relative direction test preserves the full original task and the complete three-key union. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheUnitStateOfAReachedPairAndTheOldKeySupportCondition

set_option autoImplicit false

namespace Seeker.Odds313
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

theorem paidTest {C : NNReal} (hc : 1 ≤ C) {hr : Respects C} {x s : Room}
    {w : Word Fr gTwo gTwo} (p : paid C hr x w s) (u : Pattern) :
    let a := w.append (detector u)
    charge a = keys ∧ (∀ ε, bill86 ε a = 3 * ε) ∧
    (remaining C x w ⟨gTwo,detector u⟩ ↔ differs u (patternOf s) = true) ∧
    (remaining C x w ⟨gTwo,detector u⟩ →
      Persistence307.paid C hr x a (detected u s) ∧ InClass C gTwo (detected u s) = InClass C gTwo s) ∧
    (¬ remaining C x w ⟨gTwo,detector u⟩ → ¬ ∃ y, Executes step (detector u) s y) := by
  intro a
  have total : charge a = keys := by
    rw [show a = w.append (detector u) by rfl,charge_append,p.2.2.2.1,
      Finset.union_eq_left.mpr (debit u)]
  have capOk : calibration gTwo (charge w) ≤ cap C gTwo := p.2.1.2
  rw [p.2.2.2.1] at capOk
  have iff : remaining C x w ⟨gTwo,detector u⟩ ↔ differs u (patternOf s) = true := by
    change InClass C gTwo x ⟨gTwo,w.append (detector u)⟩ ↔ _
    rw [p.2.2.2.2.2,executes,Finset.union_eq_left.mpr (debit u),and_iff_left capOk]
  refine ⟨total,Service097.priced97 _ total,iff,?_,fun no run => no (iff.mpr ((executes s u).mp run))⟩
  intro chosen
  obtain ⟨run,agree⟩ := intact s u p.2.2.1.2.1 (iff.mp chosen)
  have same := ReturnTest.agree_gives_same_profile C (detected u s) s agree
  have eq : cls C (detected u s) = cls C s := Quot.sound same
  have complete : Executes step a x (detected u s) :=
    (executes_append step w (detector u) ..).mpr ⟨s,p.1,run⟩
  refine ⟨Persistence307.budget hc hr complete ?_ total,same⟩
  intro t ht
  rw [eq]
  exact p.2.2.1.1 t ht

end Seeker.Odds313
