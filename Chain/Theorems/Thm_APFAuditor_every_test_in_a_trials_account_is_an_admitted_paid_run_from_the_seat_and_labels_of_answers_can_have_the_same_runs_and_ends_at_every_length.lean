/-
name: APFAuditor_every_test_in_a_trials_account_is_an_admitted_paid_run_from_the_seat_and_labels_of_answers_can_have_the_same_runs_and_ends_at_every_length
title: Every test in a trial's account is an admitted, paid run from the seat, and labels of answers can have the same runs and ends at every length
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 295, controls on Sib's page on the scatter, Closet f92c8ba29, auditor/295/check294, 22 December 2026; research, carried under record 196. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. eachRun: on a made occupant with capacity for the whole drawing, each completed test in a trial's account runs from the seat on the preparation, is allowed, leaves just the marked
    outputs as its records, and pays eps for each.
 2. recordControl: on two rings there is a trial with four answers of share one in four and one run for each, that does nothing. For every N, all the strings of the trial in a row have
    the same runs and the same completed ends.
note: 1 is of separate fresh launches. No bill is given there for a register that keeps the label. By 2 the lists alone do not tell which answer it was: an auxiliary record might, and its writing,
 keeping and reading would have to be exhibited. It does not deny that there are such records. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSib_with_every_record_kept_trials_in_a_row_are_one_trial_by_whose_account_the_strings_come_as_products_and_the_count_scatters_as_in_independent_trials
import Theorems.Thm_APFSib_two_members_asked_side_by_side_answer_in_the_one_share_times_the_other_and_marks_that_go_through_a_trials_own_account_give_each_answer_its_share
import Definitions.Def_APFSib_MembersAskedSideBySideTheSecondAskedAfterTheFirstAndManyAskedAtOnceOrInARow
import Definitions.Def_APFSib_MarksThatGoThroughATrialsAccountManyMembersPreparedAlikeAndTheStringThatAnAnswerSays

set_option autoImplicit false

namespace APFAuditor.Physical295

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

open APFSib.ClosingOnTheOccupant

open scoped Topology

variable {k j : ℕ} (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

theorem eachRun {g : ℕ} (m : Made) (e : NNReal) (C : ℕ → NNReal)
    (cap : ∀ i, e * (2 * i : ℕ) ≤ C i) (P : Prep g) (M : Full eps (T g) k)
    (o : Fin k) (z : Outs g)
    (mem : z ∈ endsOf (T g) (endsAfter (M.S o) P.1) (M.S o) P.1) :
    ∃ q ∈ P.1, ∃ w ∈ M.S o, ∃ a ∈ endsAfter (M.S o) P.1,
      let l := holdsOf w ++ T g a
      let D := marked z
      (∃ x : StM m g, x.2 = ∅ ∧ readAgainst (m.outs g x.1) = q) ∧
      ∀ x : StM m g, x.2 = ∅ → readAgainst (m.outs g x.1) = q →
       (∃ y : StM m g, Executes (stepM m) (testWord l D) x y ∧ y.2 = D) ∧
       CtM m e C g x ⟨g,testWord l D⟩ ∧
       calibration e g (resource g ⟨g,testWord l D⟩) = e * D.card := by
  obtain ⟨a,ha,r⟩ := List.mem_flatMap.mp mem
  obtain ⟨w,hw,r⟩ := List.mem_flatMap.mp r
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp r
  refine ⟨q,hq,w,hw,a,ha,?_,?_⟩
  · obtain ⟨x,hx⟩ := m.every g (place q)
    exact ⟨(x,∅),rfl,by rw [hx,every_combination_is_held]⟩
  · intro x hx hr
    have t := the_completed_run m e C cap (holdsOf w ++ T g a) x hx
    rw [hr] at t
    obtain ⟨⟨_,y,_,_,y1,y2,_⟩,h1,h2⟩ := t
    exact ⟨⟨y,y1,y2⟩,h1,h2⟩

include heps hT in
theorem sameBranches {n : ℕ} (M : Full eps (T n) k)
    (hm : ∀ i j, M.S i = M.S j) (N : ℕ) :
    ∀ i j, (M.inARow eps heps T hT N).S i = (M.inARow eps heps T hT N).S j := by
  induction N with
  | zero => intro i j; rfl
  | succ N ih =>
    intro i j
    simp only [Full.inARow,Full.andThen,Full.onTheSecond,Full.alongside]
    rw [hm (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1,
        ih (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2]

include heps hT in
theorem recordControl :
    ∃ M : Full eps (T 2) 4, (∀ P i, M.of eps (T 2) P i = 1/4) ∧
      ∀ (N : ℕ) (P : Prep 2) (i j : Fin (rings 4 N)),
        let W := M.inARow eps heps T hT N
        let Q := many P N
        W.S i = W.S j ∧
        endsOf (T _) (endsAfter (W.S i) Q.1) (W.S i) Q.1 =
        endsOf (T _) (endsAfter (W.S j) Q.1) (W.S j) Q.1 := by
  let S : Fin 4 → Branch 2 := fun _ => [[]]
  have a (F : Kept 2) : share eps (T 2) 1 2 [[[]]] F.1 = 1/4 := by
    have e : ract ([] : List (RMove 2)) = 1 := rfl
    have mul : backOf 1 2 ([[[]]] : List (Branch 2)) =
        ((1/4 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      norm_num [backOf, runNum, e]
    rw [(the_share_is_a_trace eps heps (T 2) (hT 2) _ _ le_rfl (by decide) _ F).1, mul,
      mul_smul_comm, mul_one, trace_smul, rho_trace F, smul_eq_mul, mul_one, Complex.ofReal_re]
  have all : ∀ F : Kept 2, ∑ i, share eps (T 2) 1 2 [S i] F.1 = 1 := by
    intro F
    norm_num [S,a F]
  let M : Full eps (T 2) 4 := ⟨2,S,by decide,all⟩
  refine ⟨M,fun P _ => a (alone P),fun N P i j => ?_⟩
  have eq := sameBranches eps heps T hT M (fun _ _ => rfl) N i j
  exact ⟨eq,by rw [eq]⟩

end APFAuditor.Physical295
