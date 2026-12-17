/-
APF Foundation Ledger — private research, Seeker 186
name: APFSeeker_the_original_service_reaches_all_five_stages_under_the_same_three_keys
title: Every stage is reached by the original service and unmonitored updates with the complete three-key bill
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Pass 185 named preparation, the original run and the unmonitored bare word of Erase151.
statement: One preparation works for both launch bits. Every phase and every finite update cut has a complete history and future admission check. The same fixed probe changes its answer between three and four.
-/
import Theorems.Thm_APFSeeker_the_unchanged_paid_questions_select_E4_without_naming_any_candidate_gate
import Theorems.Thm_APFSeeker_the_erase_statements_for_matched_circuit_tests

set_option autoImplicit false

namespace Seeker.Profile186
open APFSib.EightMarks (Net inputAt run Halves ReadByTwo QuarterTurns HalfTurn relabelNet e4Net)
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Interface149 (Phase input eight)
open Seeker.Split150 (pre tick)
open Seeker.Timed150 (j)
open Seeker.Trace150 (cut expected)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Prepare150 (knocks reached atPhase)
open Seeker.Knock132 (after)
open Seeker.Return (satisfies)
open APFPaper5.K1.SideAndRing (held knock)

open Seeker.Time185
open APFOne.TurnWriter
open Seeker.Return (cls)
open APFOccupant.OnTheOriginal (Obj profileReading)


open Seeker.Erase151 (bare)
open Seeker.Cells151 (residual)

theorem budget (C : NNReal) (hr : Respects C) (b : Bool)
    (w : LocalWord) (s : Room) (done : Complete C hr b w s) :
    calibration gTwo keys ≤ cap C gTwo := by
  have fit := done.2.1.2
  change calibration gTwo (charge w) ≤ cap C gTwo at fit
  rwa [done.2.2.2.1] at fit

/-- The prefix to each cut contains no intermediate observations. -/
theorem unmonitored (C : NNReal) (hr : Respects C) (b : Bool) (k : Fin 2)
    (w : LocalWord) (s : Room) (done : Complete C hr b w s)
    (own : ∀ i, value (s.2.1 i) = true) (t : ℕ) :
    Complete C hr b (w.append (bare k t)) (cut k s t) :=
  addRun C hr b w _ _ _ done (Erase151.runBare k s t) (Erase151.cheapBare k t)
    (Trace150.cutTask C hr k s t own done.2.2.1)

/-- An arbitrary typed suffix sees exactly five distinguishable prefix histories,
    including the input change at update zero. -/
theorem histories (C : NNReal) (hr : Respects C) (b : Bool) (k : Fin 2)
    (w : LocalWord) (s : Room) (p : Phase) (hp : atPhase k s p)
    (done : ∀ t, Complete C hr b (w.append (bare k t)) (cut k s t)) (i j : ℕ) :
    ((fun u : WordFrom Fr gTwo =>
       InClass C gTwo (launch b) ⟨u.1,(w.append (bare k i)).append u.2⟩) =
     (fun u : WordFrom Fr gTwo =>
       InClass C gTwo (launch b) ⟨u.1,(w.append (bare k j)).append u.2⟩)) ↔
       min i 4 = min j 4 := by
  have atCut (t : ℕ) := Cells151.fromPrefix C _ _ _ (done t).1 (done t).2.2.2.1
  rw [atCut,atCut]
  exact (five C k s p hp (budget C hr b _ _ (done 0)) i j).2

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (k : Fin 2) :
    ∃ n : Fin 4, ∀ b : Bool,
      let s := reached k n.val home
      HeldGrid138.OriginalRun C hr b k ∧
      Complete C hr b (pairTrial k n.val) (after k (after k s)) ∧
      Complete C hr b (startLeg k n.val) s ∧ Tested k s 0 ∧
      (∀ t, Complete C hr b ((startLeg k n.val).append (bare k t)) (cut k s t)) ∧
      ∀ p : Phase,
        let x := reached k p.val s
        let w := (startLeg k n.val).append (knocks k p.val)
        atPhase k x p ∧ Complete C hr b w x ∧
        (∀ t, Complete C hr b (w.append (bare k t)) (cut k x t)) ∧
        (∀ i j, (cls C (cut k x i) = cls C (cut k x j) ↔ min i 4 = min j 4) ∧
          (residual C (cut k x i) = residual C (cut k x j) ↔ min i 4 = min j 4)) ∧
        ∀ v, (profileReading step resource calibration (cap C) gTwo
          ⟨gTwo,(w.append (bare k 3)).append (ask k p v)⟩ (cls C (launch b)) = true ↔ v = input p) ∧
          (profileReading step resource calibration (cap C) gTwo
          ⟨gTwo,(w.append (bare k 4)).append (ask k p v)⟩ (cls C (launch b)) = true ↔ v = (!input p)) := by
  obtain ⟨n,all⟩ := Time185.original C hc hr k
  refine ⟨n,?_⟩
  intro b
  obtain ⟨orig,test,_,_,pair⟩ := all b
  have prep := beforeTests C hc hr b k n.val
  have own := drawn k n.val
  refine ⟨orig,pair,prep,test,unmonitored C hr b k _ _ prep own,?_⟩
  intro p
  let s := reached k n.val home
  let x := reached k p.val s
  have h := Prepare150.go k s 0 test.1 p.val
  have angle : Prepare150.nextPhase 0 p.val = p := by fin_cases p <;> decide
  rw [angle] at h
  have ok := addRun C hr b _ _ _ _ prep (Prepare150.runs k s p.val)
    (Prepare150.cost k p.val) (Prepare150.task C hr k p.val s own prep.2.2.1)
  have keep : x.2.1 = s.2.1 := Prepare150.own k p.val s
  have cuts := unmonitored C hr b k _ x ok (fun i => by rw [keep]; exact own i)
  have read := tested k x p h (by rw [keep]; exact namedScratch k n.val)
  refine ⟨h,ok,cuts,five C k x p h (budget C hr b _ _ ok),?_⟩
  intro v
  exact ⟨(paidRead C hr b _ _ (cuts 3) _ (Tap150.calibratedCost _ _ _)
    _ (read.2.2.2.2.2.1 v)).2.2,
    (paidRead C hr b _ _ (cuts 4) _ (Tap150.calibratedCost _ _ _)
    _ (read.2.2.2.2.2.2.1 v)).2.2⟩

end Seeker.Profile186
