/-
name: APFSib_K2_holds_in_lines_crossed_and_runs_merged_that_nothing_tells_apart_are_those_with_one_matrix_and_a_share_of_whole_bills_is_a_state_read_on_an_effect
title: K2 holds in lines crossed and runs merged that nothing tells apart are those with one matrix and a share of whole bills is a state read on an effect
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 It compares runs under one rule from an empty book. K2_by_crossings, with the raw carrier and the futures over the full menu, is the other quantifier and is kept (Auditor 328).
 Proved here: same_is_one_matrix, same_iff, effect_eq, words_nothing, num_reference, paidOne_eq, shareOne_eq, reading_formal, does_crossing, num_crossings, score_twin, read_single, mat_single, read_up, mat_down, up_fam, lost, score_one, share_of_bills, K2_in_lines.
note: The scope, in the words the author approved (record 283, Auditor 328): "We work in one example. At each occupied width we start Spencer-Brown's eight-mark modulators settled, with a reference ring beside the data rings and two wired movers. We cross selected lines in four stages per line, settling after each stage. A whole action acts on the full form. To act on the data we use completed lists that bring the reference back to its initial reading from every settled start. We read gates 3 and 7 against the reference. Every data action we use is available in this way. For a fixed start the resulting data determine every settled mark, including those of the reference and the movers. We apply the book rule once to a completed action. In this example we assign that action no record. From an empty book it is available and leaves the book empty. A positive draw leaves the rings alone and uses its listed record. We count each distinct output drawn anywhere in the whole history once, at ε. We keep the original B06 occupant, the entire task, the original joint protocol and its admission, the capacity bound, and the stated family score. A continuation must execute from the reached state and fit together with what was already spent. This says how the example is built. We make no claim about who chooses the lines, what an outside controller records or costs, or what may be seen during a crossing. Record 193 remains for the broader claim about holds of a context." That a completed action is assigned no record is a choice of the example, and is not derived from B06 (Auditor 328A). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_FormalSumsOfRunsWhatIsLostOfThemAndK2InLinesCrossed
import Theorems.Thm_APFSib_K1_holds_in_lines_crossed_on_the_occupant_drawn_in_marks_where_two_settled_forms_are_compared_by_a_bill_less_half_of_the_full_one
import Theorems.Thm_APFSib_By_any_rule_that_puts_nothing_on_an_empty_book_runs_and_then_drawing_what_stands_marked_goes_and_is_billed_a_price_for_each_mark_once
import Definitions.Def_APFSib_TheOutputsTwoSettledFormsHaveAlikeAndK1InLinesCrossed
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

theorem same_is_one_matrix (he : 0 < eps) (hT : MarksAll T) (S S' : List (DataRun n)) :
    (Same eps T S S' ↔ num S = num S') ∧ (Same eps T S S' ↔ ∀ e x : Settled' n, score eps T [e] S [x] = score eps T [e] S' [x]) := by
  have back : num S = num S' → Same eps T S S' := fun h V Uo E P => by rw [score_eq hT, score_eq hT, num_through, num_through, h]
  have single : (∀ e x : Settled' n, score eps T [e] S [x] = score eps T [e] S' [x]) → num S = num S' := fun h => by
    have t : ∀ o p : Outs n, twoEnded (phases p) (phases o) (num S) = twoEnded (phases p) (phases o) (num S') := fun o p => by
      obtain ⟨e, rfl⟩ := data_reads_anything o
      obtain ⟨x, rfl⟩ := data_reads_anything p
      have := h e x
      rw [score_eq hT, score_eq hT, number_one, number_one] at this
      exact mul_left_cancel₀ he.ne' this
    exact APFSib.K3OnTheOccupant.the_table_tells_turns_apart (funext fun o => funext fun p => t o p)
  have down : Same eps T S S' → ∀ e x : Settled' n, score eps T [e] S [x] = score eps T [e] S' [x] := fun h e x => by
    have := h [nothing] [nothing] [e] [x]
    rwa [score_eq hT, score_eq hT, num_through, num_through, num_nothing, one_mul, mul_one, one_mul, mul_one, ← score_eq hT, ← score_eq hT] at this
  exact ⟨⟨fun h => single (down h), back⟩, down, fun h => back (single h)⟩

theorem same_iff (he : 0 < eps) (hT : MarksAll T) (S S' : List (DataRun n)) : Same eps T S S' ↔ num S = num S' := (same_is_one_matrix he hT S S').1

theorem effect_eq (L : ℕ) (S : List (DataRun n)) : effect L S = effectAt L (words S) := by rw [effect, effectAt, num_eq]

theorem words_nothing (L : ℕ) : num (List.replicate L (nothing : DataRun n)) = (L : ℂ) • 1 := by
  induction L with
  | zero => simp [num]
  | succ L ih =>
    rw [List.replicate_succ, num_cons, ih, show does (nothing : DataRun n) = 1 from (does_eq _).trans mat_nothing.1]
    push_cast; rw [add_smul, one_smul, add_comm]

theorem num_reference (L : ℕ) : APFSib.K2OnTheOccupant.runNum (reference n L) = (L : ℂ) • 1 := by
  induction L with
  | zero => simp [APFSib.K2OnTheOccupant.runNum, reference]
  | succ L ih =>
    have a : reference n (L + 1) = [] :: reference n L := List.replicate_succ
    have b : APFSib.K2OnTheOccupant.runNum ([] :: reference n L) = 1 + APFSib.K2OnTheOccupant.runNum (reference n L) := by simp [APFSib.K2OnTheOccupant.runNum, ract]
    rw [a, b, ih]; push_cast; rw [add_smul, one_smul, add_comm]

theorem paidOne_eq (hT : MarksAll T) (L : ℕ) (P : Fam n) (S : List (DataRun n)) : paidOne eps T L P S = APFBuilder.AddedUp.paidAt eps (testsOf T) L (P.map data) (words S) := by
  rw [paidOne, score_eq hT, APFBuilder.AddedUp.paidAt_eq eps _ (they_test hT), num_append, words_nothing, ← num_eq, map_add]
  have : ((L : ℂ) • 1 : Matrix (Fin n) (Fin n) ℂ) = (L : ℝ) • 1 := by ext i j; simp [Matrix.smul_apply]
  rw [this, map_smul]; rfl

theorem shareOne_eq (hT : MarksAll T) (L : ℕ) (P : Fam n) (S : List (DataRun n)) : shareOne eps T L P S = APFBuilder.AddedUp.shareAt eps (testsOf T) L (P.map data) (words S) := by
  rw [shareOne, APFBuilder.AddedUp.shareAt, paidOne_eq hT, paidOne_eq hT, APFBuilder.AddedUp.paidAt_eq eps _ (they_test hT) L _ (words (List.replicate L nothing)),
    APFBuilder.AddedUp.paidAt_eq eps _ (they_test hT) L _ (reference n L), ← num_eq, words_nothing, num_reference]

theorem reading_formal (S : List (DataRun n)) : reading n (formal S) = num S := by
  rw [formal, map_list_sum, List.map_map, num]; congr 1
  refine List.map_congr_left fun u _ => ?_
  simp [reading, doesHom]

theorem does_crossing (w : List (RMove n)) : does (crossing w) = ract w := (does_eq _).trans (every_run_is_crossed w).choose_spec.2.1

theorem num_crossings (S : List (List (RMove n))) : num (S.map crossing) = APFSib.K2OnTheOccupant.runNum S := by
  rw [num, List.map_map, APFSib.K2OnTheOccupant.runNum]; congr 1; exact List.map_congr_left fun w _ => does_crossing w

/-- a score goes by the numbers, whichever words are used for the runs -/
theorem score_twin (hT : MarksAll T) {S : List (List (RMove n))} {S' : List (DataRun n)} (h : num S' = APFSib.K2OnTheOccupant.runNum S) (E P : Fam n) :
    score eps T E S' P = APFBuilder.AddedUp.runScore eps (testsOf T) (E.map data) S (P.map data) := by
  rw [score_eq hT, APFBuilder.AddedUp.runScore_eq eps _ (they_test hT), h]; rfl

theorem read_single (u : DataRun n) (r : ℝ) : reading n (MonoidAlgebra.single u r) = r • does u := by simp [reading, doesHom, MonoidAlgebra.lift_single]

theorem mat_single (w : List (RMove n)) (r : ℝ) : mat n (MonoidAlgebra.single (FreeMonoid.ofList w) r) = r • ract w := by
  have := mat_run w
  rw [show (MonoidAlgebra.single (FreeMonoid.ofList w) r : Formal n) = r • run w from by simp [run, MonoidAlgebra.smul_single], map_smul, this]

theorem read_up (X : Formal n) : reading n (up n X) = mat n X := by
  induction X using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | single w r =>
    have : up n (MonoidAlgebra.single w r) = MonoidAlgebra.single (crossing (FreeMonoid.toList w)) r := by simp [up]
    rw [this, read_single, does_crossing]; exact (mat_single (FreeMonoid.toList w) r).symm

theorem mat_down (X : MonoidAlgebra ℝ (DataRun n)) : mat n (down n X) = reading n X := by
  induction X using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | single u r =>
    have : down n (MonoidAlgebra.single u r) = MonoidAlgebra.single (FreeMonoid.ofList u.word) r := by simp [down]
    rw [this, read_single, mat_single, does_eq]; rfl

theorem up_fam (S : List (List (RMove n))) : up n (fam S) = formal (S.map crossing) := by
  induction S with
  | nil => simp [fam, formal]
  | cons w S ih =>
    have a : fam (w :: S) = run w + fam S := by simp [fam]
    have b : formal ((w :: S).map crossing) = MonoidAlgebra.of ℝ (DataRun n) (crossing w) + formal (S.map crossing) := by simp [formal]
    rw [a, map_add, ih, b]; congr 1; simp [up, run]

/-- **what the formal sums lose** -/
theorem lost (he : 0 < eps) (hT : MarksAll T) (c6 : ∀ X : Formal n, mat n X = 0 ↔ X ∈ APFBuilder.AddedUp.nullCont eps (testsOf T)) (X : MonoidAlgebra ℝ (DataRun n)) :
    reading n X = 0 ↔ X ∈ null eps T := by
  constructor
  · intro h
    have one : ∀ X : MonoidAlgebra ℝ (DataRun n), X - up n (down n X) ∈ null eps T := fun X => by
      induction X using MonoidAlgebra.induction_linear with
      | zero => simp
      | add f g hf hg => have := Submodule.add_mem _ hf hg; simp only [map_add]; convert this using 1; abel
      | single u r =>
        have a : up n (down n (MonoidAlgebra.single u r)) = MonoidAlgebra.single (crossing u.word) r := by simp [up, down]
        have b : (MonoidAlgebra.single u r - MonoidAlgebra.single (crossing u.word) r : MonoidAlgebra ℝ (DataRun n)) = r • (formal [u] - formal [crossing u.word]) := by
          simp [formal, smul_sub, MonoidAlgebra.smul_single]
        rw [a, b]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, (same_iff he hT _ _).2 ?_, rfl⟩)
        rw [num_cons, num_cons, does_crossing, does_eq]; rfl
    have two : up n (down n X) ∈ null eps T := by
      have g : down n X ∈ APFBuilder.AddedUp.nullCont eps (testsOf T) := (c6 _).1 ((mat_down X).trans h)
      generalize down n X = Y at g ⊢
      induction g using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨S, S', e, rfl⟩ := hx
        rw [map_sub, up_fam, up_fam]
        refine Submodule.subset_span ⟨_, _, (same_iff he hT _ _).2 ?_, rfl⟩
        have z : mat n (fam S - fam S') = 0 := (c6 _).2 (Submodule.subset_span ⟨S, S', e, rfl⟩)
        rw [← read_up, map_sub, map_sub, up_fam, up_fam, reading_formal, reading_formal] at z
        exact sub_eq_zero.1 z
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
    have := Submodule.add_mem _ (one X) two
    rwa [sub_add_cancel] at this
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx => obtain ⟨S, S', e, rfl⟩ := hx; rw [map_sub, reading_formal, reading_formal, (same_iff he hT S S').1 e, sub_self]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [map_smul, hx, smul_zero]

theorem score_one (e x : Settled' n) (S : List (DataRun n)) : score eps T [e] S [x] = (S.map fun u => net eps (crossed (T (data e)).lines (crossed u.lines x))).sum := by
  simp only [score, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil]
  induction S with
  | nil => rfl
  | cons u S ih => rw [List.flatMap_cons, List.sum_append, ih]; simp

/-- a share, as a share of whole bills -/
theorem share_of_bills (hT : MarksAll T) (x : Settled' n) (S : List (DataRun n)) :
    shareOne eps T S.length [x] S = (S.map fun u => bill eps (crossed (T (data x)).lines (crossed u.lines x))).sum / (S.length * (eps * (2 * n))) := by
  have full : net eps (crossed (T (data x)).lines x) = eps * n := by
    have : (marks (crossed (T (data x)).lines x)).card = 2 * n := by simp [marks, hT x, mul_comm]
    rw [net, bill, this]; push_cast; ring
  have none : ∀ L : ℕ, ((List.replicate L (nothing : DataRun n)).map fun u => net eps (crossed (T (data x)).lines (crossed u.lines x))).sum = L * (eps * n) := fun L => by
    rw [List.map_replicate, show crossed (nothing : DataRun n).lines x = x from rfl, full]; simp
  have some : ∀ S : List (DataRun n), (S.map fun u => net eps (crossed (T (data x)).lines (crossed u.lines x))).sum =
      (S.map fun u => bill eps (crossed (T (data x)).lines (crossed u.lines x))).sum - S.length * (eps * n) := fun S => by
    induction S with
    | nil => simp
    | cons u S ih => rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, List.length_cons, net]; push_cast; ring
  rw [shareOne, paidOne, paidOne, score_one, score_one, List.map_append, List.map_append, List.sum_append, List.sum_append, none, some]
  congr 1 <;> ring

theorem K2_in_lines (he : 0 < eps) {C : ℝ} (hC : eps * (2 * n) ≤ C) (hn : 2 ≤ n) (hT : MarksAll T) : K2 eps C T := by
  let ru : APFBuilder.AnyRule.AfterARecord := ⟨fun _ _ _ => True, fun s _ _ => s, fun s _ _ => s, fun _ _ => trivial, fun _ _ => rfl⟩
  have ht := they_test hT
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2, b3, b4, ⟨N, b5a, b5b, b5c, b5d, b5e⟩, b6, b7, b8, b9⟩, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ :=
    APFBuilder.AddedUp.K2_with_its_carrier_in_forms (testsOf T) ht TheMoverDrawn.byCrossings ⟨eps, he.le⟩ (fun g => ⟨eps, he.le⟩ * (2 * g : ℕ)) (fun g => le_rfl) he hn
  have nums : ∀ P P' : Fam n, number P = number P' ↔ ∀ i, count P i = count P' i := fun P P' => by
    have h := b4 (P.map data) (P'.map data)
    rw [← b5a.eq_iff, b5b, b5b] at h
    simp only [count_eq] at h; exact h
  have same := same_iff he hT
  have near : ∀ P : Prep n, ∃ (P' : Fam n) (h : number P' ≠ 0), asPrep P' h = P := fun P => by
    obtain ⟨P', h⟩ := read_off P.1
    exact ⟨P', by rw [number, h]; exact P.2, Subtype.ext h⟩
  refine
    { told := fun P P' => ?_
      number_tells := nums
      number_adds := number_append
      number_goes := number_after
      scored := score_eq hT
      one_form := fun β h => b9 β fun E P S => ?_
      one_turn_unseen := fun P P' => ?_
      numbers_near := fun x d hd => ?_
      reached := fun x y => ?_
      same_is := same
      same_singly := fun S S' => (same_is_one_matrix he hT S S').2
      same_by_counts := fun S S' => ?_
      same_goes_on := fun S S' h => ⟨fun V Uo => ?_, fun R R' h' => ?_⟩
      every_matrix := ⟨fun M => ?_, lost he hT c6.2.1⟩
      going_back := fun u => ?_
      share_is_settled := fun L S S' h P P' hp => ?_
      share_is := fun L hL S => ⟨fun P h => ?_, ?_, ?_⟩
      share_is_of_bills := fun S hS x => ⟨?_, fun u _ => ⟨fun ρ => ?_, fun w => (no_bill_is_more he.le _).trans hC⟩⟩
      draws_nothing := goes_from_everywhere_exactly_when_nothing_is_drawn
      one_future := fun ρ u v => ?_
      effects_span := fun A hA => ?_
      sure := ⟨fun L hL => ⟨?_, fun P h => ?_⟩, fun E hE h => ?_⟩
      order := fun E hE h => ?_
      kept_apart := fun L hL => ?_ }
  · have k := K1_in_lines he hC hT
    refine ⟨fun h => ((k.families_told P P').1).1 (((same_class_exactly_when_every_test_scores_alike _ P P').1).2 fun E => ?_), fun h E S => ?_⟩
    · rw [← k.families_are_run, ← k.families_are_run]; exact h E [nothing]
    · rw [score_eq hT, score_eq hT, (nums P P').2 h]
  · obtain ⟨P', rfl⟩ := read_off P
    obtain ⟨E', rfl⟩ := read_off E
    obtain ⟨S', hS⟩ := twin S
    have := h E' P' S'
    rwa [score_twin hT (twin_num hS).1, (twin_num hS).1] at this
  · refine Iff.trans ⟨fun h S => ?_, fun h S => ?_⟩ (b7 (P.map data) (P'.map data))
    · obtain ⟨S', hS⟩ := twin S
      have := h S'
      rwa [score_twin hT (twin_num hS).1, score_twin hT (twin_num hS).1] at this
    · rw [score_is, score_is]; exact h _
  · obtain ⟨P, L, h, k⟩ := b8 x d hd
    obtain ⟨P', rfl⟩ := read_off P
    exact ⟨P', L, h, k⟩
  · obtain ⟨b, hb⟩ := APFSib.K2FixedClose.every_reading_is_prepared_by_a_run (data y)
    obtain ⟨u, hu, _⟩ := every_run_is_crossed b
    exact ⟨(T (data x)).andThen u, by
      show data (crossed ((T (data x)).lines ++ u.lines) x) = _
      rw [crossed_append, hu, hT x, hb]⟩
  · rw [same]
    refine ⟨fun h P => (nums _ _).1 (by rw [number_after, number_after, h]), fun h => settled_by_the_readings _ _ fun o => ?_⟩
    obtain ⟨x, rfl⟩ := data_reads_anything o
    have := (nums _ _).2 (h [x])
    rwa [number_after, number_after, number_one] at this
  · rw [same] at h ⊢; rw [num_through, num_through, h]
  · rw [same] at h h' ⊢; rw [num_append, num_append, h, h']
  · obtain ⟨X, rfl⟩ := c6.1 M; exact ⟨up n X, read_up X⟩
  · obtain ⟨v, b, m, _⟩ := every_run_goes_back u; exact ⟨v, b, by rw [does_eq, does_eq, m]⟩
  · have a := (same S S').1 h
    have b := (nums P P').2 hp
    exact ⟨by simp only [shareOne, paidOne, score_eq hT, num_append, a, b], by simp only [effect, a]⟩
  · rw [shareOne_eq hT, effect_eq]; exact (c8 L hL (words S)).1 (asPrep P h)
  · rw [effect_eq, ← (c8 L hL (words S)).2.1]
    refine ⟨fun h P => ?_, fun h P hP => ?_⟩
    · obtain ⟨P', hP, rfl⟩ := near P; have := h P' hP; rwa [shareOne_eq hT] at this
    · rw [shareOne_eq hT]; exact h (asPrep P hP)
  · rintro ⟨S', h, l⟩
    rw [show effect L S = effect L S' by simp only [effect, (same S S').1 h], effect_eq]
    exact (c8 L hL (words S')).2.2 ⟨words S', fun _ _ _ _ => rfl, by simpa [words] using l⟩
  · rw [share_of_bills hT x S]; simp only [bill_of_a_trial]; rfl
  · obtain ⟨K, g⟩ := a_trial_goes ρ [u, T (data x)] x; exact ⟨_, g⟩
  · have a : (∀ e x : Settled' n, score eps T [e] [u] [x] = score eps T [e] [v] [x]) ↔ ∀ x : Settled' n, data (crossed u.lines x) = data (crossed v.lines x) := by
      rw [← (same_is_one_matrix he hT [u] [v]).2, same, num_cons, num_cons, does_eq, does_eq]
      refine ⟨fun h x => phases_tell _ _ ?_, fun h => ?_⟩
      · rw [u.mat_does, v.mat_does, add_right_cancel h]
      · rw [settled_by_the_readings u.mat v.mat fun o => by obtain ⟨x, rfl⟩ := data_reads_anything o; rw [← u.mat_does, ← v.mat_does, h]]
    exact ⟨a.trans (one_thing_exactly_when_one_future ρ u v), fun h => two_runs_that_do_one_thing_leave_one_form u v (a.1 h)⟩
  · refine Submodule.span_mono ?_ (c11 A hA)
    rintro _ ⟨w, rfl⟩
    exact ⟨crossing w, by simp only [effect, effectAt, num_cons, does_crossing, APFSib.K2OnTheOccupant.runNum]; simp [num]⟩
  · rw [effect_eq, ← (c12.1 L hL).1, effectAt, effectAt, ← num_eq, words_nothing, num_reference]
  · rw [shareOne_eq hT, share_goes_by_the_numbers eps ht L _ (S' := reference n L) (by rw [← num_eq, words_nothing, num_reference])]; exact (c12.1 L hL).2 (asPrep P h)
  · exact c12.2.1 E hE fun P => by obtain ⟨P', hP, rfl⟩ := near P; exact h P' hP
  · exact c13 E hE fun P => by obtain ⟨P', hP, rfl⟩ := near P; exact h P' hP
  · exact c14 L hL

end APFSib.Lines
