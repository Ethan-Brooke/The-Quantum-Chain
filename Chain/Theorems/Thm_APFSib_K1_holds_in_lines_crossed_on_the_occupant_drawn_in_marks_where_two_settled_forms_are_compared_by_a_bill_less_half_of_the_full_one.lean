/-
name: APFSib_K1_holds_in_lines_crossed_on_the_occupant_drawn_in_marks_where_two_settled_forms_are_compared_by_a_bill_less_half_of_the_full_one
title: K1 holds in lines crossed on the occupant drawn in marks where two settled forms are compared by a bill less half of the full one
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 Cross the test for the one from the other and draw what stands marked. This gives the bill. For the exact tasks of the original protocol keep the statement K1_by_crossings (Auditor 328).
 Proved here: count_eq, pairScore_eq, num_nothing, number_one, number_append, score_adds, pairScore_is_run, K1_in_lines, run_ext.
note: The scope, in the words the author approved (record 283, Auditor 328): "We work in one example. At each occupied width we start Spencer-Brown's eight-mark modulators settled, with a reference ring beside the data rings and two wired movers. We cross selected lines in four stages per line, settling after each stage. A whole action acts on the full form. To act on the data we use completed lists that bring the reference back to its initial reading from every settled start. We read gates 3 and 7 against the reference. Every data action we use is available in this way. For a fixed start the resulting data determine every settled mark, including those of the reference and the movers. We apply the book rule once to a completed action. In this example we assign that action no record. From an empty book it is available and leaves the book empty. A positive draw leaves the rings alone and uses its listed record. We count each distinct output drawn anywhere in the whole history once, at ε. We keep the original B06 occupant, the entire task, the original joint protocol and its admission, the capacity bound, and the stated family score. A continuation must execute from the reached state and fit together with what was already spent. This says how the example is built. We make no claim about who chooses the lines, what an outside controller records or costs, or what may be seen during a crossing. Record 193 remains for the broader claim about holds of a context." That a completed action is assigned no record is a choice of the example, and is not derived from B06 (Auditor 328A). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TheOutputsTwoSettledFormsHaveAlikeAndK1InLinesCrossed
import Theorems.Thm_APFSib_By_any_rule_that_puts_nothing_on_an_empty_book_runs_and_then_drawing_what_stands_marked_goes_and_is_billed_a_price_for_each_mark_once
import Definitions.Def_APFSib_TrialsMadeOfWholeRunsAndDrawingsAndARuleOfTheBookAskedOnceForEach

set_option autoImplicit false

namespace APFSib.Lines

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFBuilder.K1Closed

open APFSib.HeldRingWorld hiding D

open APFBuilder.OccupantRebuilt APFSib.K1Experiments APFSib.K1FromTheTable Matrix APFSib.K2OnTallies

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike

open APFSib.K2FixedClose hiding paidAt paidAt_eq shareAt

open APFSib.K5OnTheOccupant APFSib.DrawnOccupant APFBuilder.K1Families APFBuilder.K1Bound

open scoped ComplexOrder

variable {n : ℕ} {eps : ℝ} {T : Outs n → DataRun n}

theorem count_eq (P : Fam n) (i : Rd n) : oriented (P.map data) i = count P i := by simp [oriented, count, List.map_map, Function.comp_def]

/-- what the two numbers score is the outputs alike, less half of them all -/
theorem pairScore_eq (x y : Settled' n) : pairScore eps x y = eps * APFSib.K1OnNRings.score (phases (data x)) (phases (data y)) := by
  rw [the_score_counts_what_is_read_alike]; unfold pairScore alikeAt alike; ring

theorem num_nothing : num [(nothing : DataRun n)] = 1 := by rw [num_cons, does_eq, mat_nothing.1]; simp [num]

theorem number_one (x : Settled' n) : number [x] = phases (data x) := by simp [number, famNum]

theorem number_append (P Q : Fam n) : number (P ++ Q) = number P + number Q := by simp [number, famNum]

theorem score_adds (hT : MarksAll T) (S : List (DataRun n)) (E E' P P' : Fam n) :
    score eps T (E ++ E') S P = score eps T E S P + score eps T E' S P ∧ score eps T E S (P ++ P') = score eps T E S P + score eps T E S P' := by
  simp only [score_eq hT, number_append]
  constructor <;> simp [twoEnded, star_add, add_dotProduct, mulVec_add, dotProduct_add] <;> ring

/-- the comparison of two forms is what is paid for the one tested by the other, with nothing between -/
theorem pairScore_is_run (hT : MarksAll T) (e x : Settled' n) : score eps T [e] [nothing] [x] = pairScore eps e x := by
  rw [score_eq hT, num_nothing, number_one, number_one, pairScore_eq]; rfl

/-- **K1 in lines crossed holds** on the drawn occupant, wherever there is room for one full bill. -/
theorem K1_in_lines (he : 0 < eps) {C : ℝ} (hC : eps * (2 * n) ≤ C) (hT : MarksAll T) : K1 eps C T := by
  have sums : ReadsSideBySide (pairScore eps (n := n)) (sumScore (pairScore eps)) := by
    refine ⟨fun e p => by simp [sumScore], fun L L' M => by simp [sumScore], fun L M M' => ?_⟩
    induction L with
    | nil => simp [sumScore]
    | cons e L ih => simp only [sumScore, List.map_cons, List.sum_cons, List.map_append, List.sum_append] at ih ⊢; rw [ih]; ring
  have runs : ReadsSideBySide (pairScore eps (n := n)) fun E P => score eps T E [nothing] P :=
    ⟨fun e x => pairScore_is_run hT e x, fun L L' M => (score_adds hT _ L L' M []).1, fun L M M' => (score_adds hT _ L [] M M').2⟩
  obtain ⟨f1, f2, f3⟩ := families_are_their_joint_counts (data (n := n)) data_reads_anything (pairScore eps) he pairScore_eq _ sums
  have one := one_class_exactly_when_they_read_alike (data (n := n)) (pairScore eps) he pairScore_eq
  have cards : ∀ x : Settled' n, (marks x).card ≤ 2 * n := fun x => (Finset.card_le_univ _).trans (by simp [mul_comm])
  have le : ∀ x : Settled' n, bill eps x ≤ eps * (2 * n) := fun x => mul_le_mul_of_nonneg_left (by exact_mod_cast cards x) he.le
  have run : ∀ e x : Settled' n, (marks (crossed (T (data e)).lines x)).card = (alikeAt e x).card := fun e x => by
    have h := pairScore_is_run (eps := 1) hT e x
    have g : score 1 T [e] [nothing] [x] = net 1 (crossed (T (data e)).lines x) := by simp [score, nothing, crossed, TheMoverDrawn.run]
    rw [g, net, bill, pairScore] at h
    have : ((marks (crossed (T (data e)).lines x)).card : ℝ) = (alikeAt e x).card := by linarith
    exact_mod_cast this
  refine ⟨?_, one, data_reads_anything, fun e x => ⟨run e x, pairScore_is_run hT e x⟩, ⟨he, ?_, fun x => ⟨le x, (le x).trans hC⟩⟩,
    fun ρ e x => ⟨a_trial_goes ρ _ x, by rw [drawn_in_a_trial]; exact run e x, by rw [bill_of_a_trial, pairScore, bill, show through' [T (data e)] x = crossed (T (data e)).lines x from rfl, run e x], fun w => (no_bill_is_more he.le _).trans hC⟩,
    the_whole_drawing,
    fun E P => ?_,
    fun E P => congrFun (congrFun ((one_score _).unique runs sums) E) P, f2, fun P P' => by simpa only [count_eq] using f3 P P'⟩
  · have := APFAuditor.Paid278.paid (Q := Settled' n) (W := Rd n) (fun x i => if data x i = true then (1 : ℝ) else -1) (half_pos he)
    have e : (fun e x : Settled' n => ∑ i, eps / 2 * ((if data e i = true then (1 : ℝ) else -1) * if data x i = true then (1 : ℝ) else -1)) = pairScore eps := by
      funext e x
      rw [← sums.member e x, f1]; simp only [count_eq, APFAuditor.Direct279.joint, count]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases h : data e i <;> cases h' : data x i <;> simp [h, h']
    rw [e] at this; exact this
  · obtain ⟨x, hx⟩ := data_reads_anything (n := n) fun _ => true
    refine ⟨x, ?_⟩
    have : (marks x).card = 2 * n := by simp [marks, hx, mul_comm]
    rw [bill, this]; push_cast; ring
  · rw [f1]; simp only [count_eq, APFAuditor.Direct279.joint]

@[ext] theorem run_ext {u v : DataRun n} (h : u.lines = v.lines) : u = v := by cases u; cases v; cases h; rfl

end APFSib.Lines
