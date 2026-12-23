/-
name: APFAuditor_five_answers_of_one_trial_of_which_two_agree_in_all_later_shares_while_the_runs_behind_them_differ_in_number_and_gross_bill
title: Five answers of one trial, of which two agree in all later shares while the runs behind them differ in number and gross bill
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 293, two controls on what completed readings tell, Closet 3f276ad79, auditor/293/check, 22 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 five: one preparation and one apparatus with five answers, one branch to each. The first two change names and all later shares agree, answer by answer. Behind the first is one
 completed test that pays 2 n eps, and behind the second nine that pay 10 n eps. The fifth answer has share nought, and its four tests pay 4 n eps in all.
note: A control on `NothingLaterTells`. It leaves open whether the runs behind an answer are a record of the trial. No evidence that an answer of share nought comes. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Theorems.Thm_APFAuditor_the_reference_runs_behind_a_question_after_a_change_and_behind_the_two_run_together_can_differ_in_number_and_in_gross_bill_while_the_amount_agrees
import Theorems.Thm_APFSib_with_every_record_an_answer_what_each_answer_leaves_is_one_vector_whose_size_is_its_share_and_trials_that_leave_the_same_vectors_agree_in_every_later_question
import Theorems.Thm_APFSib_a_number_for_each_answer_of_a_trial_with_every_record_kept_that_meets_six_conditions_is_the_answers_share_and_the_shares_meet_them
import Definitions.Def_APFAuditor_TheGrossBillOfAListOfCompletedEnds
import Definitions.Def_APFSib_ATrialWithEveryRecordKeptWhatIsAskedAfterAnAnswerAndWhenLaterQuestionsAgreeAnswerByAnswer
import Definitions.Def_APFSib_OneAskingAfterAnotherAMemberHeldBesideAndWhatIsAskedOfChancesOfRecords

set_option autoImplicit false

namespace APFAuditor.Later293

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

open APFSib.ClosingOnTheOccupant APFBuilder.OneTrial APFAuditor.Reference293

variable {n : ℕ} (eps : ℝ) (heps : 0 < eps)
  (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

include heps hT in
theorem unit (S : Branch n) (h : runNum S = 1) (F : Kept n) :
    share eps (T n) 1 2 [S] F.1 = 1/4 := by
  have a : backOf 1 2 [S] = ((1/4 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    norm_num [backOf, h]
  rw [(the_share_is_a_trace eps heps (T n) (hT n) _ _ le_rfl (by decide) _ F).1, a,
    mul_smul_comm, mul_one, trace_smul, rho_trace F, smul_eq_mul, mul_one, Complex.ofReal_re]

include heps hT in
theorem null (S : Branch n) (h : runNum S = 0) (F : Kept n) :
    share eps (T n) 1 2 [S] F.1 = 0 := by
  rw [(the_share_is_a_trace eps heps (T n) (hT n) _ _ le_rfl (by decide) _ F).1]
  simp [backOf,h]

theorem raw (S : Branch n) (a : Outs n) :
    paid eps (T n) S [[a]] =
      gross eps (completed (T n) S [a]) - (completed (T n) S [a]).length * (eps*n) := by
  simp only [paid,List.map_singleton,List.sum_singleton]
  rw [what_is_paid_run_by_run eps T, undoOffset]
  rfl

include heps hT in
theorem five (a : Outs n) (ha : famNum [a] ≠ 0) :
    let P : Prep n := ⟨[a],ha⟩
    ∃ M : Full eps (T n) 5,
      let zs := fun i => completed (T n) (M.S i) [a]
      NothingLaterTells eps (T n) M (M.named eps (T n) (Equiv.swap 0 1)) P P ∧
      M.of eps (T n) P 0 = 1/4 ∧ M.of eps (T n) P 1 = 1/4 ∧ M.of eps (T n) P 4 = 0 ∧
      (zs 0).length = 1 ∧ (zs 1).length = 9 ∧ (zs 4).length = 4 ∧
      gross eps (zs 0) = 2*eps*n ∧ gross eps (zs 1) = 10*eps*n ∧ gross eps (zs 4) = 4*eps*n := by
  intro P
  obtain ⟨w,hw⟩ := the_turn_right_round_is_a_run (n := n)
  let A : Branch n := [[]]
  let B : Branch n := [[],[],w]
  let Z : Branch n := [[],w]
  have e : ract ([] : List (RMove n)) = 1 := rfl
  have u : runNum A = 1 := by simp [A, runNum, e]
  have v : runNum B = 1 := by simp [B, runNum, hw, e]
  have z : runNum Z = 0 := by simp [Z, runNum, hw, e]
  let S : Fin 5 → Branch n := ![A,B,A,A,Z]
  have all : ∀ F : Kept n, ∑ o, share eps (T n) 1 2 [S o] F.1 = 1 := by
    intro F
    simp [Fin.sum_univ_succ, S, unit eps heps T hT _ u, unit eps heps T hT _ v, null eps heps T hT _ z]
    norm_num
  let M : Full eps (T n) 5 := ⟨2,S,by decide,all⟩
  have same : NothingLaterTells eps (T n) M (M.named eps (T n) (Equiv.swap 0 1)) P P := by
    apply nothing_later_tells eps heps (T n) (hT n)
    intro i
    change does 2 (S i) *ᵥ _ = does 2 (S (Equiv.swap 0 1 i)) *ᵥ _
    fin_cases i
    · change does 2 A *ᵥ _ = does 2 B *ᵥ _
      rw [does,does,u,v]
    · change does 2 B *ᵥ _ = does 2 A *ᵥ _
      rw [does,does,v,u]
    all_goals rfl
  have la : (completed (T n) A [a]).length = 1 := by simp [completed,endsOf,endsAfter,A]
  have lb : (completed (T n) B [a]).length = 9 := by simp [completed,endsOf,endsAfter,B]
  have lz : (completed (T n) Z [a]).length = 4 := by simp [completed,endsOf,endsAfter,Z]
  have f : gross eps (completed (T n) A [a]) = 2*eps*n := by
    have y : completed (T n) A [a] = [doneTo (T n a) a] := by simp [completed,endsOf,endsAfter,A,holdsOf,doneTo]
    rw [y,gross,List.map_singleton,List.sum_singleton,what_reads_marked_at_the_end _ _ _ (hT n a)]
    simp [alike]
    ring
  have g : paid eps (T n) B [[a]] = paid eps (T n) A [[a]] := by
    rw [paid_eq eps (T n) (hT n),paid_eq eps (T n) (hT n),u,v]
  have t : paid eps (T n) Z [[a]] = 0 := by
    rw [paid_eq eps (T n) (hT n),z]
    simp
  rw [raw,raw,la,lb,f] at g
  rw [raw,lz] at t
  push_cast at g t
  refine ⟨M,same,unit eps heps T hT A u (alone P),unit eps heps T hT B v (alone P),
    null eps heps T hT Z z (alone P),la,lb,lz,f,?_,?_⟩
  · change gross eps (completed (T n) B [a]) = _
    linarith
  · change gross eps (completed (T n) Z [a]) = _
    linarith

end APFAuditor.Later293
