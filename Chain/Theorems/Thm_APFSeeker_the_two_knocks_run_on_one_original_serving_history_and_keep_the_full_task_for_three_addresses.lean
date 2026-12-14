/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 133
name: APFSeeker_the_two_knocks_run_on_one_original_serving_history_and_keep_the_full_task_for_three_addresses
title: The original serving word and two native knocks keep the whole task and three-address bill
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 133. Seeker 132, original service, Paper 24 comparison.
statement: Two successive uses reach the stated readings with original admission, full task and whole-prefix future guards.
-/
import Theorems.Thm_APFSeeker_two_successive_original_ring_knocks_exclude_every_fixed_real_part_response

set_option autoImplicit false
open APFPaper1.Continuation APFOne APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open APFOne.OccupiedFlight (charge charge_append)
open Seeker.Derivation (sameWord)
open Seeker.Domain089 (afterService89)
open Seeker.Dispatch (keys)
open Seeker.Return (satisfies)
open Seeker.Pair083 (named83)
open Seeker.Price086 (bill86)
open Seeker.Knock132
open APFPaper5.K1.SideAndRing (held)
open Seeker.Domain089 (context89)

open Seeker.TurnReading133 (reading noRealPartTwoKnocks)

namespace Seeker.Paper24Trial

theorem namedTwice (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2) :
    let x := start site b named83
    let s := afterService89 named83
    let y := after k s
    let z := after k y
    let w := (wholeWord k).append (nativeWord k)
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    InClass C gTwo x sameWord.val ∧
    (∀ j, held (context89 s.2 j)) ∧
    Executes step (nativeWord k) s y ∧ Executes step (nativeWord k) y z ∧
    reading k y.2 = Complex.I * reading k s.2 ∧
    reading k z.2 = Complex.I * reading k y.2 ∧
    (¬ ∃ a : ℂ, ((reading k s.2).re : ℂ) * a = reading k y.2 ∧
                ((reading k y.2).re : ℂ) * a = reading k z.2) ∧
    satisfies C hr s ∧ satisfies C hr y ∧ satisfies C hr z ∧
    Executes step w x z ∧ InClass C gTwo x ⟨gTwo,w⟩ ∧ charge w = keys ∧
    (∀ ε : NNReal, bill86 ε w = 3 * ε) ∧
    (∀ {t : Ctx} (u : Word Fr gTwo t), InClass C gTwo x ⟨t,w.append u⟩ ↔
      (∃ v, Executes step u z v) ∧ calibration gTwo (keys ∪ charge u) ≤ cap C gTwo) := by
  intro x s y z w
  obtain ⟨owner, member, _, admitted, _, _, _, _, _, _, _, _, taskS, both,
    run1, _, heldY, turn1, _, _, firstRun, prefixAd, taskY, _, paid, _, _⟩ := named C hc hr b k
  have run2 := nativeRuns k y
  have run : Executes step w x z :=
    (executes_append step (wholeWord k) (nativeWord k) x z).2 ⟨y,firstRun,run2⟩
  have price : charge w = keys := by
    change charge ((wholeWord k).append (nativeWord k)) = keys
    rw [charge_append,paid,Finset.union_eq_left.mpr (nativeCost k)]
  have yOwn : (afterMem k s.2).1 = s.2.1 := by
    have h := APFSib.OriginalReEntry.each_knock_keeps_the_own_cells s.2
    fin_cases k
    · exact h.1
    · exact h.2
  have taskZ := keepTask C hr k y (fun j => by
    change LawsOfForm.value ((afterMem k s.2).1 j) = true
    rw [yOwn]; exact ownAtSettlement named83 j) taskY
  have budget := prefixAd.2
  change calibration gTwo (charge (wholeWord k)) ≤ cap C gTwo at budget
  rw [paid] at budget
  refine ⟨owner,member,admitted,both,run1,run2,turn1,(coordinates k y.2 (heldY k)).1,
    noRealPartTwoKnocks k s.2 both,taskS,taskY,taskZ,run,
    ⟨⟨z,run⟩,?_⟩,price,?_,?_⟩
  · change calibration gTwo (charge w) ≤ cap C gTwo
    rwa [price]
  · intro ε
    change ε * calibration gTwo (charge w) = 3 * ε
    rw [price, ServingMotion.exact_bill site, mul_comm]
  · intro t u
    rw [Close124.fitsAfter C _ run,price]

end Seeker.Paper24Trial
