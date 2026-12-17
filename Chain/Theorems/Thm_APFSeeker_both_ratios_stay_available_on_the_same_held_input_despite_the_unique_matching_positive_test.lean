/-
APF Foundation Ledger — private research, Seeker 208
name: APFSeeker_both_ratios_stay_available_on_the_same_held_input_despite_the_unique_matching_positive_test
title: The original trial pays one identical bill for each field alternative even when the same positive check brackets the choice
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Original OneWorld word rules, Seeker 138, 150, 173, 204, 205 and 207.
statement: The original trial pays one identical bill for each field alternative even when the same positive check brackets the choice. The physical application uses the supplied original receiver only. Each alternative is a separately offered word.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_trial_preserves_all_tasks_and_priced_futures_under_both_early_choices
import Theorems.Thm_APFSeeker_the_same_positive_mark_guard_can_precede_either_return_even_when_both_knocks_are_available

set_option autoImplicit false

namespace Seeker.Route208

open APFOne APFPaper1.Continuation APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Interface149 (eight)
open Seeker.Time185 Seeker.Frame194
open APFPaper6.TurnRule3 (Num4)
open APFSib.TwoModulators (halfTurnRenaming)
open Seeker.Mass206 Seeker.Clock200 Seeker.Flanks201 Seeker.Shared202 Seeker.Fixed204
open Seeker.Joint205
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickSecond madePairF gainPair)
open APFPaper6.TurnRule3 (V3)
open Seeker.Kept198 (word applyWire W runsWire)
open Seeker.Knock132 (after nativeWord)
open LawsOfForm
open Seeker.Mass207
open Seeker.Contact (Memory)

theorem bracket (C : NNReal) {s : Bool} (r : Executes step Coupling.trial (launch s) s0)
    (a : Pair) (g : Bool) (b : Option Bool) (ok : permitted a g = true) :
    let w := ((checked a g b).append combine).append (ask g)
    charged C s w (prepared a (finishAt (near b))) throughKeys 8 := by
  have u := (guardedReturn C r a g b).2 ok
  have run := (withSameTest a g ok b).2
  refine account C s _ _ _ _ ((executes_append step _ _ _ _).mpr ⟨_,u.1,run⟩) ?_
    (by simpa using (throughCost b).2)
  rw [charge_append,u.2.1]
  exact Finset.union_eq_left.mpr (Finset.Subset.trans (askCost g)
    (Finset.Subset.trans sevenOld (Finset.subset_insert _ _)))

theorem finalTest (C : NNReal) (hr : Respects C) {s : Bool}
    (r : Executes step Coupling.trial (launch s) s0) (a : Pair) (b : Option Bool) :
    InClass C gTwo (launch s) ⟨gTwo,recording a b⟩ ↔ b = none ∧ 9 ≤ cap C gTwo := by
  have h := (throughEnd C hr r a b).2.2.2.2.2.2.2.2.2.2.1
  change ((∃ z, Executes step (recording a b) (launch s) z) ∧
    calibration gTwo (charge (recording a b)) ≤ _) ↔ _
  rw [h,(basicPrices a false b).2.2.2.1,(probeCost b).2]

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (s : Bool) (a : Pair) :
    HeldGrid138.OriginalRun C hr s 0 ∧ Complete C hr s Coupling.trial s0 ∧
    charged C s lead source sevenKeys 7 ∧
    charged C s (earlyLoad a) (prepared a source) sevenKeys 7 ∧
    paidTask C hr source ∧ paidTask C hr (prepared a source) ∧ paired (prepared a source) a ∧
    (∀ b : Option Bool, returnedRun C hr s a b ∧
      (InClass C gTwo (launch s) ⟨gTwo,returning a b⟩ ↔ 8 ≤ cap C gTwo) ∧
      (InClass C gTwo (launch s) ⟨gTwo,recording a b⟩ ↔ b = none ∧ 9 ≤ cap C gTwo) ∧
      (prepared a (finishAt (near b))).1.2 hub hub = answerAt (near b) ∧
      ∀ g : Bool, (InClass C gTwo (launch s) ⟨gTwo,(checked a g b).append combine⟩ ↔
        permitted a g = true ∧ 8 ≤ cap C gTwo) ∧
        (permitted a g = true → charged C s (((checked a g b).append combine).append (ask g))
          (prepared a (finishAt (near b))) throughKeys 8)) ∧
    (∀ i : Bool, (prepared a (finishAt (near none))).1.2 ≠
      (prepared a (finishAt (near (some i)))).1.2) := by
  obtain ⟨origin,c,_⟩ := exactOriginal C hc hr s
  refine ⟨origin,c,account C s _ _ _ _ (sourceRun c.1) leadPrice (by simpa using counts.1),
    account C s _ _ _ _ (earlyRun c.1 a) (loadedPrice a) (by simpa using counts.1),
    fun p h => ⟨Set.mem_singleton _,onSource C hr p h source.1.2⟩,readyTask C hr a,
    (setPair a _).1,?_,separateResults a⟩
  intro b
  have z := throughEnd C hr c.1 a b
  exact ⟨z,by simpa using z.2.2.2.1.2.2.2.1,finalTest C hr c.1 a b,
    (bookAtReturn a b b).2.2,fun g => ⟨(guardedReturn C c.1 a g b).1,bracket C c.1 a g b⟩⟩

theorem choiceMatrix (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (s t g : Bool) (b : Option Bool) :
    let a := phasePair t
    (InClass C gTwo (launch s) ⟨gTwo,checked a g b⟩ ↔ t = g ∧ 7 ≤ cap C gTwo) ∧
    (InClass C gTwo (launch s) ⟨gTwo,(checked a g b).append combine⟩ ↔
      t = g ∧ 8 ≤ cap C gTwo) ∧
    (InClass C gTwo (launch s) ⟨gTwo,returning a b⟩ ↔ 8 ≤ cap C gTwo) := by
  have c := (exactOriginal C hc hr s).2.1
  have m := (named C hc hr s (phasePair t)).2.2.2.2.2.2.2.1 b
  exact ⟨(checkedPaid C c.1 _ _ _).trans (and_congr (matching t g) Iff.rfl),
    (guardedReturn C c.1 _ _ _).1.trans (and_congr (matching t g) Iff.rfl),m.2.1⟩

end Seeker.Route208
