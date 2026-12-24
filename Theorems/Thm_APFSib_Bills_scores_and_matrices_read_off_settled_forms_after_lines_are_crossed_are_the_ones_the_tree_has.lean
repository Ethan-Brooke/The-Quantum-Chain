/-
name: APFSib_Bills_scores_and_matrices_read_off_settled_forms_after_lines_are_crossed_are_the_ones_the_tree_has
title: Bills scores and matrices read off settled forms after lines are crossed are the ones the tree has
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 A family is a list of settled forms. A run is lines crossed that bring the reference back, and runs merged are a list of runs. A bill is a price for each output that stands marked at the end. No name of a ring move is used in the definitions.
 Proved here: data_restOf, num_cons, num_append, number_alone, number_after_one, does_eq, num_eq, number_after, does_is_settled, data_after, net_eq, score_is, score_eq, read_off, twin, twin_num, does_andThen, num_through.
note: Research, carried under record 196. It stands under no end by itself. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_FamiliesRunsMergedBillsScoresAndTheMatrixOfARunInLinesCrossed
import Theorems.Thm_APFSib_Fourteen_results_said_of_runs_of_crossings_on_the_drawn_form_among_them_that_a_familys_number_is_its_members_numbers_added_up
import Definitions.Def_APFSib_FamiliesDrawingsNumbersSharesAndThePartsOfTheFieldsEndAndTheCirclesEndWithRunsOfCrossings

set_option autoImplicit false

namespace APFSib.Lines

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish

open APFSib.HeldRingWorld hiding D

open APFBuilder.OccupantRebuilt APFSib.K1Experiments APFSib.K1FromTheTable Matrix APFSib.K2OnTallies

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike

open APFSib.K2FixedClose hiding paidAt paidAt_eq shareAt

open APFSib.K5OnTheOccupant APFSib.DrawnOccupant

variable {n : ℕ}

theorem data_restOf (o : Outs n) : data (restOf o) = o := by
  let O : Outs (n + 1) := fun q => Fin.cases (motive := fun _ => Bool) false (fun r => o (r, q.2)) q.1
  have e : TheMoverDrawn.reads (restOf o).1 = O := by
    show TheMoverDrawn.reads (TheMoverDrawn.rest _ _) = O
    rw [TheMoverDrawn.reads_rest]; funext ⟨r, b⟩
    refine Fin.cases ?_ (fun r => ?_) r <;> cases b <;> simp [TheMoverDrawn.asOuts, O]
  show readAgainst (TheMoverDrawn.reads _) = o
  rw [e]; funext ⟨r, b⟩
  have t : ∀ a c : Bool, against false false a c = (a, c) := by decide
  cases b <;> simp [readAgainst, O, t]

theorem num_cons (u : DataRun n) (S : List (DataRun n)) : num (u :: S) = does u + num S := by simp [num]

theorem num_append (S S' : List (DataRun n)) : num (S ++ S') = num S + num S' := by simp [num]

theorem number_alone (r : Fin n) : number (alone r) = Pi.single r (-2) := by
  funext q
  simp only [number, alone, List.map_cons, List.map_nil, data_restOf, famNum, List.sum_cons, List.sum_nil, add_zero, Pi.add_apply, phases]
  by_cases h : q = r
  · subst h; simp [ph]; norm_num
  · simp [ph, h]

theorem number_after_one (u : DataRun n) (P : Fam n) : number (after [u] P) = u.mat *ᵥ number P := by
  induction P with
  | nil => simp [number, after, famNum]
  | cons x P ih =>
    have a : number (x :: P) = phases (data x) + number P := by simp [number, famNum]
    have b : number (after [u] (x :: P)) = phases (data (crossed u.lines x)) + number (after [u] P) := by simp [number, famNum, after]
    rw [a, b, ih, mulVec_add, u.mat_does]

theorem does_eq (u : DataRun n) : does u = u.mat := by
  ext a r
  show -(1 / 2) * number (after [u] (alone r)) a = _
  rw [number_after_one, number_alone]; simp [mulVec, dotProduct_single]; ring

theorem num_eq (S : List (DataRun n)) : num S = APFSib.K2OnTheOccupant.runNum (words S) := by
  rw [number_of_merged, num]; congr 1; exact List.map_congr_left fun u _ => does_eq u

/-- **2.** Crossing does to a family's number what the matrix does, -/
theorem number_after (S : List (DataRun n)) (P : Fam n) : number (after S P) = num S *ᵥ number P := by
  induction S with
  | nil => simp [number, after, num, famNum]
  | cons u S ih =>
    have a : after (u :: S) P = after [u] P ++ after S P := by simp [after]
    have b : ∀ Q R : Fam n, number (Q ++ R) = number Q + number R := fun Q R => by simp [number, famNum]
    rw [a, b, ih, number_after_one, num_cons, add_mulVec, does_eq]

/-- **2.** and one form shows that no other matrix would do. -/
theorem does_is_settled (u : DataRun n) (X : Matrix (Fin n) (Fin n) ℂ) (h : ∀ x : Settled' n, phases (data (crossed u.lines x)) = X *ᵥ phases (data x)) : X = does u := by
  rw [does_eq]; exact u.mat_is_settled X h

theorem data_after (S : List (DataRun n)) (P : Fam n) : (after S P).map data = endsAfter (words S) (P.map data) := by
  simp only [after, endsAfter, words, List.map_flatMap, List.flatMap_map, List.map_map]
  exact List.flatMap_congr fun u _ => List.map_congr_left fun x _ => u.does x

theorem net_eq (eps : ℝ) (x : Settled' n) : net eps x = eps * ((marked (data x)).card : ℝ) - eps * (2 * n) / 2 := rfl

/-- **3.** the score is the tree's -/
theorem score_is (eps : ℝ) (T : Outs n → DataRun n) (E : Fam n) (S : List (DataRun n)) (P : Fam n) :
    score eps T E S P = APFBuilder.AddedUp.runScore eps (testsOf T) (E.map data) (words S) (P.map data) := by
  simp only [score, APFBuilder.AddedUp.runScore, APFBuilder.AddedUp.membersBills, endsOf, words, List.map_flatMap, List.flatMap_map, List.map_map]
  congr 1
  refine List.flatMap_congr fun e _ => List.flatMap_congr fun u _ => List.map_congr_left fun x _ => ?_
  show net eps _ = _
  rw [net_eq, show crossed (T (data e)).lines (crossed u.lines x) = crossed (u.lines ++ (T (data e)).lines) x from (crossed_append _ _ _).symm, ← what_is_read_at_the_end]; rfl

variable {eps : ℝ} {T : Outs n → DataRun n}

theorem score_eq (hT : MarksAll T) (E : Fam n) (S : List (DataRun n)) (P : Fam n) : score eps T E S P = eps * twoEnded (number P) (number E) (num S) := by
  rw [score_is, APFBuilder.AddedUp.runScore_eq eps _ (they_test hT), num_eq]; rfl

/-- every family of readings is read off a family of forms -/
theorem read_off (L : List (Outs n)) : ∃ P : Fam n, P.map data = L := ⟨L.map restOf, by rw [List.map_map]; exact (List.map_congr_left fun o _ => data_restOf o).trans (List.map_id _)⟩

/-- any list of runs of ring moves has a list of runs of crossings with the same matrices, one by one -/
theorem twin (S : List (List (RMove n))) : ∃ S' : List (DataRun n), S'.map does = S.map ract := by
  induction S with
  | nil => exact ⟨[], rfl⟩
  | cons w S ih =>
    obtain ⟨S', h⟩ := ih
    obtain ⟨u, _, m, _⟩ := every_run_is_crossed w
    exact ⟨u :: S', by rw [List.map_cons, List.map_cons, h, does_eq, m]⟩

theorem twin_num {S : List (List (RMove n))} {S' : List (DataRun n)} (h : S'.map does = S.map ract) : num S' = APFSib.K2OnTheOccupant.runNum S ∧ S'.length = S.length :=
  ⟨by rw [num, h]; rfl, by simpa using congrArg List.length h⟩

theorem does_andThen (u v : DataRun n) : does (u.andThen v) = does v * does u := by rw [does_eq, does_eq, does_eq, (mat_andThen u v).1]

theorem num_through (V S Uo : List (DataRun n)) : num (through V S Uo) = num V * num S * num Uo := by
  have a : ∀ (w v : DataRun n) (Uo : List (DataRun n)), ((Uo.map fun u => (u.andThen w).andThen v).map does).sum = does v * does w * num Uo := fun w v Uo => by
    induction Uo with
    | nil => simp [num]
    | cons u Uo ih => simp only [List.map_cons, List.sum_cons, ih, does_andThen, num, mul_add, Matrix.mul_assoc]
  have b : ∀ (v : DataRun n) (S Uo : List (DataRun n)), ((S.flatMap fun w => Uo.map fun u => (u.andThen w).andThen v).map does).sum = does v * num S * num Uo := fun v S Uo => by
    induction S with
    | nil => simp [num]
    | cons w S ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih, a, num_cons, mul_add, add_mul]
  induction V with
  | nil => simp [through, num]
  | cons v V ih =>
    rw [through, List.flatMap_cons, num, List.map_append, List.sum_append, b, show ((V.flatMap fun v => S.flatMap fun w => Uo.map fun u => (u.andThen w).andThen v).map does).sum = num (through V S Uo) from rfl, ih]
    simp only [num, List.map_cons, List.sum_cons, add_mul]

end APFSib.Lines
