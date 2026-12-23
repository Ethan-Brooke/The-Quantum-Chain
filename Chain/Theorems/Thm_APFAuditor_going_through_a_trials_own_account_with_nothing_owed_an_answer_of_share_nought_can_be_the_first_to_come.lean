/-
name: APFAuditor_going_through_a_trials_own_account_with_nothing_owed_an_answer_of_share_nought_can_be_the_first_to_come
title: Going through a trial's own account with nothing owed, an answer of share nought can be the first to come
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 294, controls on the rule of Sib 664 and on row 4404, Closet fd794310d, auditor/294/check294, 22 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 accountStart: two rings that read alike, and two answers. The runs of the first answer cancel, so its share is nought, and the second carries the whole. Its account is gone through as it
 is listed, with nothing owed at the start. The first answer to come is the one of share nought, in the account and in its marks. In the long run it comes nought of the time.
note: A control on "an answer comes when one of its outputs is drawn and nothing is owed to it". For an answer of share nought the rule gives how often nought, and not that it never comes.
 The branch has runs, so the condition on an answer to which no run leads is kept. Set in the tree without its raised step limit, which the proof does not need. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSib_finitely_many_marks_can_keep_a_trials_account_and_run_so_every_trial_meets_the_five_conditions_and_gives_each_answer_its_share
import Definitions.Def_APFSib_ARuleOnFinitelyManyStatesDrawnAsMarksAndTheMarksOfAnAccount

set_option autoImplicit false

namespace APFAuditor.X294

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

open APFSib.ClosingOnTheOccupant

open scoped Topology

variable {k j : ℕ} (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

include heps hT in
theorem accountStart :
    ∃ M : Full eps (T 2) 2, ∃ P : Prep 2,
    let A := accountOf (T 2) M.S P.1
    ∃ hA : 0 < A.length, M.of eps (T 2) P 0 = 0 ∧
      coming A hA (fun _ => 0) 0 = some 0 ∧
      (marksOf A hA (fun _ => 0)).comes 0 = 0 ∧
      (marksOf A hA (fun _ => 0)).howOften 0 = 0 := by
  obtain ⟨w,hw⟩ := the_turn_right_round_is_a_run (n := 2)
  let S : Fin 2 → Branch 2 := ![[[],w],[[]]]
  have e : ract ([] : List (RMove 2)) = 1 := rfl
  have all : ∀ F : Kept 2, ∑ i, share eps (T 2) 1 1 [S i] F.1 = 1 := by
    rw [all_iff eps heps (T 2) (hT 2) 1 le_rfl S]
    simp [Fin.sum_univ_two,S,does,runNum,hw,e]
  let M : Full eps (T 2) 2 := ⟨1,S,le_rfl,all⟩
  let P := ones 2 (by decide)
  let A := accountOf (T 2) M.S P.1
  let d : Fin 2 → ℕ := fun _ => 0
  have z : M.of eps (T 2) P 0 = 0 := by
    rw [of_vec eps heps (T 2) (hT 2)]
    simp [M,S,does,runNum,hw,e]
  obtain ⟨G,sh⟩ := nets_and_share eps heps T hT P M
  have g := net_nonneg eps heps T hT P M
  have hA : 0 < A.length := (out_of_its_own_runs eps heps T hT P M A (List.Perm.refl _) d).choose
  have entry0 : entry A hA 0 = (0,true) := by
    unfold entry
    simp only [Nat.zero_mod]
    change ((0:Fin 2),doneTo (T 2 (fun _ => false)) (fun _ => false) (0,false)) = _
    rw [show doneTo (T 2 (fun _ => false)) (fun _ => false) = fun _ => true from hT 2 _]
  have first : coming A hA d 0 = some 0 := by simp [coming,entry0,owed,d]
  refine ⟨M,P,hA,z,first,?_,(marksOf_howOften A hA d g G 0).trans ((sh 0).trans z)⟩
  have init : comesAt A d (atStart A hA d) = some 0 :=
    (comesAt_eq A hA d g 0).trans first
  have wh : wait (settle A hA d) (comesAt A d) (atStart A hA d) = 0 := by
    apply Nat.eq_zero_of_le_zero
    exact Nat.sInf_le (show comesAt A d ((settle A hA d)^[0] (atStart A hA d)) ≠ none by
      rw [Function.iterate_zero_apply,init]; simp)
  change (marksOf A hA d).comes 0 = 0
  rw [APFSib.ClosingOnTheOccupant.marksOf,drawnAs_comes]
  simp only [Nat.zero_div,Function.iterate_zero_apply,nextAnswer,wh,init]
  rfl

end APFAuditor.X294
