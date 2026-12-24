/-
name: APFSib_K5_holds_in_lines_crossed_where_what_an_event_does_beside_a_reference_is_one_map_keeps_what_is_positive_and_returns_a_share_of_whole_bills_that_is_a_trace
title: K5 holds in lines crossed where what an event does beside a reference is one map keeps what is positive and returns a share of whole bills that is a trace
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 An event is a list of branches, and a branch is merged runs.
 Proved here: act_eq, asks_eq, own_eq, own_nothing, returned_eq, returned_goes, beside_numbers, there_is_one_beside, K5_in_lines.
note: The scope, in the words the author approved (record 283, Auditor 328): "We work in one example. At each occupied width we start Spencer-Brown's eight-mark modulators settled, with a reference ring beside the data rings and two wired movers. We cross selected lines in four stages per line, settling after each stage. A whole action acts on the full form. To act on the data we use completed lists that bring the reference back to its initial reading from every settled start. We read gates 3 and 7 against the reference. Every data action we use is available in this way. For a fixed start the resulting data determine every settled mark, including those of the reference and the movers. We apply the book rule once to a completed action. In this example we assign that action no record. From an empty book it is available and leaves the book empty. A positive draw leaves the rings alone and uses its listed record. We count each distinct output drawn anywhere in the whole history once, at ε. We keep the original B06 occupant, the entire task, the original joint protocol and its admission, the capacity bound, and the stated family score. A continuation must execute from the reached state and fit together with what was already spent. This says how the example is built. We make no claim about who chooses the lines, what an outside controller records or costs, or what may be seen during a crossing. Record 193 remains for the broader claim about holds of a context." That a completed action is assigned no record is a choice of the example, and is not derived from B06 (Auditor 328A). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_AnEventOfMergedRunsAndWhatItReturnsBesideAReferenceAndK5InLinesCrossed
import Theorems.Thm_APFSib_K4_holds_in_lines_crossed_where_each_members_own_runs_are_there_go_in_either_order_leave_the_other_members_answers_alone_and_merged_are_all_the_context_does
import Definitions.Def_APFSib_ARunAtTheFirstMemberAndAtTheSecondAndK4InLinesCrossed

set_option autoImplicit false

namespace APFSib.Lines

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFBuilder.K1Closed

open APFSib.HeldRingWorld hiding D

open APFBuilder.OccupantRebuilt APFSib.K1Experiments APFSib.K1FromTheTable Matrix APFSib.K2OnTallies

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike

open APFSib.K2FixedClose hiding paidAt paidAt_eq shareAt

open APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant APFSib.DrawnOccupant

open scoped ComplexOrder

variable {k n : ℕ} {eps : ℝ}

theorem act_eq (N L : ℕ) (E : Ev n) : act N L E = actOf N L (E.map words) := by
  rw [act, actOf, List.map_map]; congr 3; funext S; rw [num_eq]; rfl

theorem asks_eq (N L : ℕ) (E : Ev n) : asks N L E = backOf N L (E.map words) := by
  rw [asks, backOf, List.map_map]; congr 3; funext S; rw [num_eq]; rfl

theorem own_eq (T : Outs n → DataRun n) (S : List (DataRun n)) (P : Fam n) : own eps T S P = APFBuilder.AddedUp.ownScore eps (testsOf T) (words S) (P.map data) := by
  rw [own, score_is, data_after]; rfl

theorem own_nothing {T : Outs n → DataRun n} (hT : MarksAll T) (L : ℕ) (P : Fam n) : own eps T (List.replicate L nothing) P = APFBuilder.AddedUp.ownScore eps (testsOf T) (reference n L) (P.map data) := by
  rw [own_eq, APFBuilder.AddedUp.ownScore_eq eps _ (they_test hT), APFBuilder.AddedUp.ownScore_eq eps _ (they_test hT), ← num_eq, words_nothing, num_reference]

theorem returned_eq {T : Outs n → DataRun n} (hT : MarksAll T) (N L : ℕ) (E : Ev n) (P : Fam n) : returned eps T N L E P = APFBuilder.AddedUp.returnedBy eps (testsOf T) N L (E.map words) (P.map data) := by
  rw [returned, APFBuilder.AddedUp.returnedBy, own_nothing hT, List.map_map]; congr 3; funext S; exact own_eq T S P

/-- events of one list of matrices return the same -/
theorem returned_goes {T : Outs n → List (Hold n)} (hT : ∀ o, Tests (T o) o) (N L : ℕ) {E E' : Event n} (h : E.map APFSib.K2OnTheOccupant.runNum = E'.map APFSib.K2OnTheOccupant.runNum) (P : List (Outs n)) :
    APFBuilder.AddedUp.returnedBy eps T N L E P = APFBuilder.AddedUp.returnedBy eps T N L E' P := by
  have c : ∀ E : Event n, E.map (fun S => APFBuilder.AddedUp.ownScore eps T S P) = (E.map APFSib.K2OnTheOccupant.runNum).map fun M => eps * twoEnded (famNum P) (famNum P) (Mᴴ * M) := fun E => by
    rw [List.map_map]; exact List.map_congr_left fun S _ => APFBuilder.AddedUp.ownScore_eq eps T hT S P
  rw [APFBuilder.AddedUp.returnedBy, APFBuilder.AddedUp.returnedBy, c, c, h]

theorem beside_numbers {E : Ev n} {Z : Ev (k * n)} (h : Beside E Z) : (Z.map words).map APFSib.K2OnTheOccupant.runNum = (besideReference k (E.map words)).map APFSib.K2OnTheOccupant.runNum := by
  induction h with
  | nil => rfl
  | cons a _ ih =>
    have c : ∀ (S : Branch n) (E : Event n), besideReference k (S :: E) = S.map (secondRun k) :: besideReference k E := fun _ _ => rfl
    rw [List.map_cons, List.map_cons, ih, List.map_cons, c, List.map_cons, ← num_eq, num_seconds a, runNum_seconds, num_eq]

theorem there_is_one_beside (k : ℕ) (E : Ev n) : ∃ Z : Ev (k * n), Beside E Z := by
  have one : ∀ S : List (DataRun n), ∃ Z : List (DataRun (k * n)), List.Forall₂ AtSecond S Z := fun S => by
    induction S with
    | nil => exact ⟨[], .nil⟩
    | cons v S ih => obtain ⟨Z, h⟩ := ih; exact ⟨_ :: Z, .cons (second_there v).1 h⟩
  induction E with
  | nil => exact ⟨[], .nil⟩
  | cons S E ih => obtain ⟨Z, h⟩ := ih; obtain ⟨Y, h'⟩ := one S; exact ⟨Y :: Z, .cons h' h⟩

theorem K5_in_lines (he : 0 < eps) (hn : 2 ≤ n) (T : ∀ g : ℕ, Outs g → DataRun g) (hT : ∀ g, MarksAll (T g)) (N L : ℕ) (hN : 1 ≤ N) (hL : 1 ≤ L) (E : Ev n) : K5 n eps T N L E := by
  let ru : APFBuilder.AnyRule.AfterARecord := ⟨fun _ _ _ => True, fun s _ _ => s, fun s _ _ => s, fun _ _ => trivial, fun _ _ => rfl⟩
  obtain ⟨a, ⟨_, _, _, D, hD⟩, b, _, ⟨d1, d2⟩, e, f, g1, g2⟩ :=
    APFSib.TheMoverDrawn.K5_by_crossings ⟨eps, he.le⟩ (fun g => ⟨eps, he.le⟩ * (2 * g : ℕ)) (fun g => le_rfl) he hn (fun g => testsOf (T g)) (fun g => they_test (hT g)) N L hN hL (E.map words)
  have near : ∀ (g : ℕ) (P : Prep g), ∃ (P' : Fam g) (h : number P' ≠ 0), asPrep P' h = P := fun g P => by
    obtain ⟨P', h⟩ := read_off P.1
    exact ⟨P', by rw [number, h]; exact P.2, Subtype.ext h⟩
  have order : ∀ (k : ℕ) (u : DataRun k) (v : DataRun n) (Uo V : DataRun (k * n)), AtFirst u Uo → AtSecond v V → ∀ z : Settled' (k * n), data (crossed Uo.lines (crossed V.lines z)) = data (crossed V.lines (crossed Uo.lines z)) := fun k u v Uo V hU hV z => by
    have o := (the_members_runs_on_a_pair u.word v.word).2 (data z)
    have hu : does Uo = ract (firstRun n u.word) := by rw [(first_iff u Uo).1 hU, does_eq, (a_members_run_in_the_context u.word v.word).1]; rfl
    have hv : does V = ract (secondRun k v.word) := by rw [(second_iff v V).1 hV, does_eq, (a_members_run_in_the_context u.word v.word).2]; rfl
    rw [does_the_same hu, does_the_same hv, does_the_same hv, does_the_same hu, o]
  have acts : ∀ (k : ℕ) (Z : Ev (k * n)), Beside E Z → act N L Z = withReference k (act N L E) := fun k Z h => by
    rw [act_eq, act_eq, ← (b k).1, act_goes_by_the_numbers N L (beside_numbers h)]
  have ret : ∀ (k : ℕ) (Z : Ev (k * n)), Beside E Z → ∀ P : Fam (k * n), returned eps (T (k * n)) N L Z P = APFBuilder.AddedUp.returnedBy eps (testsOf (T (k * n))) N L (besideReference k (E.map words)) (P.map data) := fun k Z h P => by
    rw [returned_eq (hT _), returned_goes (they_test (hT _)) N L (beside_numbers h)]
  have all : ∀ c : ℝ → Prop, (∀ P : Fam n, number P ≠ 0 → c (returned eps (T n) N L E P)) ↔ ∀ P : Prep n, c (APFBuilder.AddedUp.returnedBy eps (testsOf (T n)) N L (E.map words) P.1) := fun c =>
    ⟨fun h P => by obtain ⟨P', hP, rfl⟩ := near n P; have := h P' hP; rwa [returned_eq (hT n)] at this, fun h P hP => by rw [returned_eq (hT n)]; exact h (asPrep P hP)⟩
  refine
    { beside_any := fun k => ⟨?_, there_is_one_beside k E, order k⟩
      one_family_tells := ?_
      let_be := fun k Z h => ⟨acts k Z h, fun X Y => ?_, fun Ψ hΨ => ?_, fun h1 R X => ?_⟩
      bills := fun k Z h S _ s _ w z => ⟨fun ρ => by obtain ⟨K, g⟩ := a_trial_goes ρ [s, w] z; exact ⟨_, g⟩, bill_of_a_trial [s, w] z, fun w' => no_bill_is_more he.le _⟩
      positive := ⟨fun k Z h R hR => ?_, ?_⟩
      returned_is := fun P h => ?_
      no_more := fun h => ?_
      the_whole := ⟨?_, fun h k Z hZ P hP => ?_⟩ }
  · obtain ⟨z₀, hz⟩ := data_reads_anything (n := k * n) fun _ => true
    refine ⟨z₀, fun x y => ?_⟩
    obtain ⟨v, v', hv⟩ := ((a k).1 (data x) (data y)).2
    refine ⟨crossing v, crossing v', crossing (firstRun n v), crossing (secondRun k v'), (first_iff _ _).2 ?_, (second_iff _ _).2 ?_, ?_⟩
    · rw [does_crossing, does_crossing, (a_members_run_in_the_context v v').1]
    · rw [does_crossing, does_crossing, (a_members_run_in_the_context v v').2]
    · rw [Pair, does_the_same (does_crossing _), does_the_same (does_crossing _), hz]; exact hv
  · obtain ⟨D', hD', rfl⟩ := near _ D
    exact ⟨D', hD', hD⟩
  · rw [acts k Z h, act_eq]; exact (b k).2.1 X Y
  · rw [acts k Z h, act_eq]; exact (b k).2.2.1 Ψ (by simpa only [act_eq] using hΨ)
  · rw [acts k Z h, act_eq]; exact (b k).2.2.2 (by rw [← asks_eq]; exact h1) R X
  · rw [acts k Z h, act_eq]; exact d1 k R hR
  · rw [act_eq]; exact d2
  · rw [returned_eq (hT n), act_eq]; exact e (asPrep P h)
  · obtain ⟨f1, f2⟩ := f ((all fun r => r ≤ 1).1 h)
    refine ⟨fun R hR => by rw [act_eq]; exact f1 R hR, fun k Z hZ P hP => ?_⟩
    rw [ret k Z hZ]; exact f2 k (asPrep P hP)
  · rw [act_eq]; exact (all fun r => r = 1).trans g1
  · rw [ret k Z hZ]; exact g2 ((all fun r => r = 1).1 h) k (asPrep P hP)

end APFSib.Lines
