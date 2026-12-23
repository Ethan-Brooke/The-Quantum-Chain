/-
name: APFAuditor_the_reference_runs_behind_a_question_after_a_change_and_behind_the_two_run_together_can_differ_in_number_and_in_gross_bill_while_the_amount_agrees
title: The reference runs behind a question after a change and behind the two run together can differ in number and in gross bill while the amount agrees
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 293, two controls on what completed readings tell, Closet 3f276ad79, auditor/293/check, 22 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 actualPair: a change of one branch, run three ways with two that cancel, and the question that does nothing. The completed ends of the answers agree up to order, and so does the
 amount that each is measured against. But one reference has one completed test and pays 2 n eps in all, and the other has nine and pays 10 n eps in all.
note: A limit of row 4386: `OfTheTrial` compares the ends and the amount, and not the reference runs. That the difference must change a chance is not said. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFAuditor_TheGrossBillOfAListOfCompletedEnds
import Theorems.Thm_APFBuilder_a_question_asked_after_a_change_and_the_two_run_together_are_one_trial_run_for_run_with_the_same_ends_the_same_bills_and_the_same_whole
import Definitions.Def_APFBuilder_TheCompletedEndsThatAnEventLeavesOnAStateTheWholeItIsMeasuredAgainstAndWhatItIsForANumberToBeAFactOfTheTrial

set_option autoImplicit false

namespace APFAuditor.Reference293

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

open APFSib.ClosingOnTheOccupant APFBuilder.OneTrial

variable {n : ℕ} (eps : ℝ) (heps : 0 < eps)
  (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

theorem undoOffset (zs : List (Outs n)) :
    (zs.map fun z => eps * (marked z).card - eps * (2 * n) / 2).sum =
      gross eps zs - zs.length * (eps * n) := by
  unfold gross
  induction zs with
  | nil => simp
  | cons z zs ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih,List.length_cons]
    push_cast
    ring

theorem singleRef (P : List (Outs n)) :
    let zs := completed (T n) (reference n 1) P
    paid eps (T n) (reference n 1) [P] = gross eps zs - zs.length * (eps * n) := by
  intro zs
  simp only [paid, List.map_singleton, List.sum_singleton]
  rw [what_is_paid_run_by_run eps T, undoOffset]
  rfl

include heps hT in
theorem good {S : Branch n} (hs : runNum S = 1) :
    ∀ F : Kept n, share eps (T n) 1 1 [S] F.1 = 1 := by
  apply (the_bills_say eps heps (T n) (hT n) 1 1 le_rfl le_rfl [S]).2.mpr
  simp [backOf,hs]

include heps hT in
theorem actualPair (a : Outs n) (ha : famNum [a] ≠ 0) :
    let F : Kept n := ⟨[[a]], [a], by simp, ha⟩
    ∃ (p : Change eps (T n)) (q : Question eps (T n)) (P : List (Outs n)),
      let r := changeThenAsk eps heps (T n) (hT n) p q
      let G := changed eps heps (T n) (hT n) p F
      let us := completed (T n) (reference n 1) [a]
      let vs := completed (T n) (reference n 1) P
      G.1 = [P] ∧ r.N = 1 ∧ r.L = 1 ∧ q.N = 1 ∧ q.L = 1 ∧
      (trial (T n) r.E F.1).Perm (trial (T n) q.E G.1) ∧ whole eps (T n) r F = whole eps (T n) q G ∧
      us.length = 1 ∧ vs.length = 9 ∧ gross eps vs = gross eps us + 8 * eps * n ∧
      gross eps us = 2 * eps * n ∧ gross eps vs = 10 * eps * n ∧
      (0 < n → ∃ z ∈ vs, marked z ≠ Finset.univ) := by
  intro F
  obtain ⟨w, hw⟩ := the_turn_right_round_is_a_run (n := n)
  let S : Branch n := [[], [], w]
  have eq : runNum S = 1 := by
    simp [S, runNum, hw, show ract ([] : List (RMove n)) = 1 from rfl]
  let p : Change eps (T n) := ⟨1,1,[S],le_rfl,le_rfl,good eps heps T hT eq⟩
  have ref : runNum (reference n 1) = 1 := by simp [reference_num]
  let q : Question eps (T n) := ⟨1,1,[reference n 1],le_rfl,le_rfl,fun G => (good eps heps T hT ref G).le⟩
  let P := endsAfter S [a]
  let G := changed eps heps (T n) (hT n) p F
  let r := changeThenAsk eps heps (T n) (hT n) p q
  have b : G.1 = [P] := by simp [G,changed,endsKept,p,F,P]
  have len1 : (completed (T n) (reference n 1) [a]).length = 1 := by
    simp [completed,endsOf,endsAfter,reference]
  have len9 : (completed (T n) (reference n 1) P).length = 9 := by
    simp [completed,endsOf,P,S,endsAfter,reference]
  have den := the_same_whole eps heps (T n) (hT n) p q F
  refine ⟨p,q,P,b,rfl,rfl,rfl,rfl,one_trial (T n) q.E p.E F.1,den,len1,len9,?_⟩
  change (↑(1 : ℕ) : ℝ) * paid eps (T n) (reference n 1) [[a]] =
    (↑(1 : ℕ) : ℝ) * paid eps (T n) (reference n 1) G.1 at den
  rw [b, singleRef eps T [a], singleRef eps T P] at den
  rw [len1,len9] at den
  push_cast at den
  have full : gross eps (completed (T n) (reference n 1) [a]) = 2 * eps * n := by
    have u : completed (T n) (reference n 1) [a] = [doneTo (T n a) a] := by
      simp [completed, endsOf, endsAfter, reference, holdsOf, doneTo]
    rw [u, gross, List.map_singleton, List.sum_singleton, what_reads_marked_at_the_end _ _ _ (hT n a)]
    simp [alike]
    ring
  have hi : gross eps (completed (T n) (reference n 1) P) = 10 * eps * n := by linarith
  refine ⟨by linarith, full, hi, ?_⟩
  intro hn
  by_contra! no
  let vs := completed (T n) (reference n 1) P
  have z : gross eps vs = 18 * eps * n := by
    have g : vs.map (fun z => eps * (marked z).card) = vs.map (fun _ => eps * ((n : ℝ) * 2)) := by
      apply List.map_congr_left
      intro v hv
      rw [no v hv]
      simp
    have len : vs.length = 9 := len9
    rw [gross,g,List.map_const',len,List.sum_replicate,nsmul_eq_mul]
    push_cast
    ring
  change gross eps vs = _ at hi
  have pos : 0 < eps * (n : ℝ) := mul_pos heps (by exact_mod_cast hn)
  linarith

theorem singleton_ok (a : Outs 2) : famNum [a] ≠ 0 := by
  intro e
  have t := congrFun e 0
  simp only [famNum, List.map_singleton, List.sum_singleton, phases, Pi.zero_apply] at t
  cases h : a (0,false) <;> cases j : a (0,true) <;> simp [h,j,ph] at t

end APFAuditor.Reference293
