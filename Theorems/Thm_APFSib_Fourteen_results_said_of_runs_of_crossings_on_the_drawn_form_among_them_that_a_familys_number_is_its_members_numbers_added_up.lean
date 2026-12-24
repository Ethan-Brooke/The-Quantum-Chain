/-
name: APFSib_Fourteen_results_said_of_runs_of_crossings_on_the_drawn_form_among_them_that_a_familys_number_is_its_members_numbers_added_up
title: Fourteen results said of runs of crossings on the drawn form among them that a familys number is its members numbers added up
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 Wherever a statement of the tree speaks of a run of ring moves, here it speaks of a DataRun: lines crossed that bring the reference back. end_02 has no run in it. The numbers are those of the list of twenty.
 Proved here: number_of_merged, merged_are_crossed, one_form_by_crossings, end_02_a_familys_number_is_its_members_sum, the_number_is_the_vector, end_03_one_number_one_form, end_01_one_drawing_one_form, end_04_the_places_are_the_grid, each_line_once, all_once_is_the_common_knock, end_05_the_fields_end, the_same_as_the_runs_across, end_06_the_circles_end, a_heading_turn_is_a_run, end_07_the_exchange_is_the_heading_turn_and_two_crossings, end_08_own_lines_and_heading_turns_generate_every_complex_map, the_same_maps, between, end_09_K2_on_numbers, end_10_K2_read_on_S, end_11_K1_on_tallies, act_goes_by_the_numbers, share_goes_by_the_numbers, end_12_the_older_K5_on_two_data_rings, end_13_the_far_end, end_14_the_fragment_with_runs_of_crossings, the_other_six_are_on_the_same_form.
note: The scope, in the words the author approved (record 283, Auditor 328): "We work in one example. At each occupied width we start Spencer-Brown's eight-mark modulators settled, with a reference ring beside the data rings and two wired movers. We cross selected lines in four stages per line, settling after each stage. A whole action acts on the full form. To act on the data we use completed lists that bring the reference back to its initial reading from every settled start. We read gates 3 and 7 against the reference. Every data action we use is available in this way. For a fixed start the resulting data determine every settled mark, including those of the reference and the movers. We apply the book rule once to a completed action. In this example we assign that action no record. From an empty book it is available and leaves the book empty. A positive draw leaves the rings alone and uses its listed record. We count each distinct output drawn anywhere in the whole history once, at ε. We keep the original B06 occupant, the entire task, the original joint protocol and its admission, the capacity bound, and the stated family score. A continuation must execute from the reached state and fit together with what was already spent. This says how the example is built. We make no claim about who chooses the lines, what an outside controller records or costs, or what may be seen during a crossing. Record 193 remains for the broader claim about holds of a context." That a completed action is assigned no record is a choice of the example, and is not derived from B06 (Auditor 328A). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_FamiliesDrawingsNumbersSharesAndThePartsOfTheFieldsEndAndTheCirclesEndWithRunsOfCrossings
import Theorems.Thm_APFSib_Lines_crossed_that_leave_the_reference_ring_reading_as_it_did_are_a_run_and_every_hold_of_the_data_is_had_by_one_and_equal_runs_leave_one_form_in_every_mark
import Theorems.Thm_APFSib_What_a_run_of_crossings_does_to_a_familys_number_is_one_matrix_that_the_crossings_settle_and_each_run_has_a_way_back_whose_matrix_is_the_adjoint
import Definitions.Def_APFSib_ARunOnTheDataAsLinesCrossedThatBringTheReferenceBackToItsReading
import Definitions.Def_APFSib_TheMatrixOfARunOnTheDataAndRunsOneAfterAnotherAndTheRunsThatTest

set_option autoImplicit false

namespace APFSib.DrawnOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish

open APFSib.HeldRingWorld hiding D

open APFBuilder.OccupantRebuilt APFSib.K1Experiments APFSib.K1FromTheTable Matrix APFSib.K2OnTallies

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike

open APFSib.K2FixedClose hiding paidAt paidAt_eq shareAt

open APFSib.K5OnTheOccupant APFMark.Inside APFBuilder.FamiliesAsForms APFBuilder.Derived662 APFBuilder.Derived661

open APFSib.TheMoverDrawn hiding reads

open scoped ComplexOrder

variable {n : ℕ}

theorem number_of_merged (S : List (DataRun n)) : APFSib.K2OnTheOccupant.runNum (words S) = (S.map DataRun.mat).sum := by
  rw [APFSib.K2OnTheOccupant.runNum, words, List.map_map]; rfl

/-- any runs of ring moves, merged, are had by as many runs of crossings of the same matrices -/
theorem merged_are_crossed (S : List (List (RMove n))) : ∃ S' : List (DataRun n), S'.length = S.length ∧ APFSib.K2OnTheOccupant.runNum (words S') = APFSib.K2OnTheOccupant.runNum S := by
  induction S with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons w S ih =>
    obtain ⟨S', l, h⟩ := ih
    obtain ⟨u, _, m, _⟩ := every_run_is_crossed w
    refine ⟨u :: S', by simp [l], ?_⟩
    rw [number_of_merged] at h ⊢
    rw [List.map_cons, List.sum_cons, h, m]; simp [APFSib.K2OnTheOccupant.runNum]

/-- the questions made of crossings tell apart all that any question does -/
theorem one_form_by_crossings {T : Outs n → DataRun n} (hT : MarksAll T) : OneFormBy T = OneForm (testsOf T) := by
  have ht := they_test hT
  funext P P'
  refine propext ⟨fun h x => ?_, fun h A S L c => h _⟩
  obtain ⟨⟨A, L, S⟩, c1, c2⟩ := x
  obtain ⟨A', _, a⟩ := merged_are_crossed A
  obtain ⟨S', l, s⟩ := merged_are_crossed S
  have q := (APFBuilder.AddedUp.its_own_reverse_exactly_when_paid_alike (1 : ℝ) one_ne_zero _ _).1 (h A' S' L ⟨c1, by simpa [words, l] using c2⟩)
  refine (APFBuilder.AddedUp.its_own_reverse_exactly_when_paid_alike (1 : ℝ) one_ne_zero _ _).2 ?_
  change APFBuilder.AddedUp.paidAt 1 (testsOf T) L (endsAfter (words A') P) (words S') = APFBuilder.AddedUp.paidAt 1 (testsOf T) L (endsAfter (words A') P') (words S') at q
  change APFBuilder.AddedUp.paidAt 1 (testsOf T) L (endsAfter A P) S = APFBuilder.AddedUp.paidAt 1 (testsOf T) L (endsAfter A P') S
  rw [APFBuilder.AddedUp.paidAt_eq 1 _ ht, APFBuilder.AddedUp.paidAt_eq 1 _ ht, endsAfter_num, endsAfter_num] at q ⊢
  rwa [a, s] at q

/-- **2. A family's number is its members' sum.** -/
theorem end_02_a_familys_number_is_its_members_sum (F : Finset (Settled' n)) (r : Fin n) : numberBy F r = ∑ x ∈ F, signsAt x r := by
  have e : ∀ x : Settled' n, signsAt x r = ∑ ab : Bool × Bool, if data x (r, false) = ab.1 ∧ data x (r, true) = ab.2 then (⟨signZ ab.1, signZ ab.2⟩ : GaussianInt) else 0 := fun x => by
    rw [Finset.sum_eq_single (data x (r, false), data x (r, true))]
    · simp [signsAt]
    · rintro ⟨a, b⟩ _ h
      rw [if_neg]; rintro ⟨h1, h2⟩; exact h (Prod.ext h1.symm h2.symm)
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ab _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rfl

theorem the_number_is_the_vector (F : Finset (Settled' n)) (r : Fin n) : (1 + Complex.I) * famNum (familyOf F) r = ((numberBy F r : GaussianInt) : ℂ) := by
  have one : ∀ x : Settled' n, (1 + Complex.I) * ph (data x (r, false)) (data x (r, true)) = ((signsAt x r : GaussianInt) : ℂ) := fun x => by
    cases h : data x (r, false) <;> cases h' : data x (r, true) <;> simp [signsAt, h, h', ph, signZ, GaussianInt.toComplex_def] <;> ring_nf <;> simp <;> ring
  have l : ∀ L : List (Outs n), (L.map phases).sum r = (L.map fun o => phases o r).sum := fun L => by
    induction L with
    | nil => rfl
    | cons o L ih => simp [ih]
  rw [end_02_a_familys_number_is_its_members_sum, map_sum, famNum, l, familyOf, List.map_map, Finset.sum_map_toList, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => one x

/-- **3. One number, one form;** and families of one form have every reading of the one number alike. -/
theorem end_03_one_number_one_form (T : Outs n → DataRun n) (hT : MarksAll T) (F F' : Finset (Settled' n)) :
    (numberBy F = numberBy F' → OneFormBy T (familyOf F) (familyOf F')) ∧
    (OneFormBy T (familyOf F) (familyOf F') → ∀ A : Matrix (Fin n) (Fin n) GaussianInt, Aᴴ = A →
      twoEnded (famNum (familyOf F)) (famNum (familyOf F)) (A.map GaussianInt.toComplex) = twoEnded (famNum (familyOf F')) (famNum (familyOf F')) (A.map GaussianInt.toComplex)) := by
  rw [one_form_by_crossings hT]
  refine ⟨fun h => APFBuilder.AddedUp.families_of_one_number_are_one_form _ (they_test hT) _ _ ?_, fun h A hA => APFBuilder.AddedUp.one_form_has_one_reading _ (they_test hT) _ _ h A hA⟩
  funext r
  have ne : (1 + Complex.I) ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
  exact mul_left_cancel₀ ne (by rw [the_number_is_the_vector, the_number_is_the_vector, h])

/-- **1. One drawing, one form.** -/
theorem end_01_one_drawing_one_form (T : Outs n → DataRun n) (hT : MarksAll T) (F F' : Finset (Settled' n)) (h : drawingBy F = drawingBy F') : OneFormBy T (familyOf F) (familyOf F') :=
  (end_03_one_number_one_form T hT F F').1 (by funext r; simp only [numberBy, h])

variable {d : ℕ}

/-- **4. The places are the grid.** -/
theorem end_04_the_places_are_the_grid (T : Outs (d + 1) → DataRun (d + 1)) (hT : MarksAll T)
    (Made : List (Fin d × Bool) → Prop) (hM0 : Made []) (hMt : ∀ h w, Made (h :: w) → Made w) :
    (∀ h w w', placeBy T w = placeBy T w' → placeBy T (h :: w) = placeBy T (h :: w')) ∧
    ∃ E : {p : Quot (OneFormBy T) // ∃ w, Made w ∧ placeBy T w = p} → (Fin d → ℤ), Function.Injective E ∧
      E ⟨placeBy T [], [], hM0, rfl⟩ = 0 ∧
      (∀ w (hw : Made w), E ⟨placeBy T w, w, hw, rfl⟩ = steps w) ∧
      (∀ (h : Fin d × Bool) w (hw : Made (h :: w)),
        E ⟨placeBy T (h :: w), h :: w, hw, rfl⟩ = (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + E ⟨placeBy T w, w, hMt h w hw, rfl⟩) ∧
      ∀ v, (∃ p, E p = v) ↔ ∃ w, Made w ∧ steps w = v := by
  unfold placeBy
  rw [one_form_by_crossings hT]
  exact APFBuilder.AddedUp.the_places_are_the_grid (testsOf T) (they_test hT) Made hM0 hMt

theorem each_line_once (l : List (Fin n)) : DoesOnData (l.reverse.map fun r => Sum.inl r.succ) (l.map RMove.knock) := by
  induction l with
  | nil => exact fun _ => rfl
  | cons r l ih =>
    intro x
    rw [List.reverse_cons, List.map_append, crossed_append]
    have a := own_line_does r 1 (crossed (l.reverse.map fun r => Sum.inl r.succ) x)
    show data (crossed (ownLine r 1) _) = doneTo (holdsOf (l.map RMove.knock) ++ [holdOf (.knock r)]) (data x)
    rw [a, ih, doneTo_append]; rfl

theorem all_once_is_the_common_knock : (allOnce n).mat = Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ) ∧ ∀ x : Settled' n, data (crossed (allOnce n).lines x) = cknock (data x) := by
  have m : (allOnce n).mat = Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [(DataRun.mat_of (u := allOnce n) (each_line_once _)).1]
    have := APFSib.FewerMoves.round_num (n := n) 1
    simpa [APFSib.FewerMoves.round] using this
  refine ⟨m, fun x => phases_tell _ _ ?_⟩
  rw [(allOnce n).mat_does, m, smul_mulVec, one_mulVec]
  funext r
  show Complex.I * ph (data x (r, false)) (data x (r, true)) = ph (cknock (data x) (r, false)) (cknock (data x) (r, true))
  have t : ∀ a b : Bool, Complex.I * ph a b = ph (xor b (!false)) (xor a (!true)) := by
    intro a b; cases a <;> cases b <;> simp [ph]
  exact t _ _

/-- **5. The field's end.** A family of settled forms at each point. Each data ring's line crossed once, at every point, turns its number by a quarter, and no question made of
crossings sees it. -/
theorem end_05_the_fields_end (e : ℝ) (T : Outs n → DataRun n) (hT : MarksAll T) {Pt : Type*} (F : Pt → List (Outs n)) :
    (∀ p, famNum (takenBy [allOnce n] (F p)) = Complex.I • famNum (F p)) ∧
    ∀ p L (S : List (DataRun n)), shareBy e T L (takenBy [allOnce n] (F p)) S = shareBy e T L (F p) S := by
  have k : ∀ P : List (Outs n), takenBy [allOnce n] P = P.map cknock := fun P => by
    simp only [takenBy, words, endsAfter, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine List.map_congr_left fun o _ => ?_
    obtain ⟨x, rfl⟩ := data_reads_anything o
    rw [← (allOnce n).does, all_once_is_the_common_knock.2]
  have h := APFBuilder.AddedUp.the_fields_end_on_held_rings e (testsOf T) (they_test hT) F
  exact ⟨fun p => by rw [k]; exact h.1 p, fun p L S => by rw [k]; exact h.2 p L (words S)⟩

theorem the_same_as_the_runs_across (l : List MarkRing) : APFSib.K2OnTheOccupant.runNum (words (throughLink l)) = APFSib.K2OnTheOccupant.runNum (APFSib.OnMarks.runsAcross l) := by
  have o : ∀ k, (own (0 : Fin 1) k).mat = ract (APFBuilder.Derived658.knocks k) := fun k => (DataRun.mat_of (u := own (0 : Fin 1) k) (own_line_does 0 k)).1
  induction l with
  | nil => rfl
  | cons z l ih =>
    have a : throughLink (z :: l) = [own 0 (if outR z false then 2 else 0), own 0 (if outR z true then 3 else 1)] ++ throughLink l := rfl
    have b : APFSib.OnMarks.runsAcross (z :: l) = APFSib.OnMarks.runsOfRing z ++ APFSib.OnMarks.runsAcross l := rfl
    rw [number_of_merged] at ih ⊢
    rw [a, b, runNum_append, ← ih, List.map_append, List.sum_append]
    congr 1
    simp only [List.map_cons, List.map_nil, o, APFSib.OnMarks.runsOfRing, APFSib.K2OnTheOccupant.runNum]

open APFOccupant.Crossings in
/-- **6. The circle's end.** To pass a link by crossings multiplies the number of what passes by the link's number, and the turns so made fill the circle to any fineness. -/
theorem end_06_the_circles_end :
    (∀ (l : List MarkRing) (P : List (Outs 1)), famNum (takenBy (throughLink l) P) = ((APFSib.OnMarks.crossingOf l 1 : GaussianInt) : ℂ) • famNum P) ∧
    ∀ σ : GaussianInt →+* GaussianInt, DenseRange (fun w : List (List MarkRing × Bool) => turnOf (APFOccupant.Crossings.runNum APFSib.OnMarks.crossingOf σ w)) := by
  refine ⟨fun l P => ?_, APFSib.OnMarks.the_circles_end_on_marks.2⟩
  rw [takenBy, endsAfter_num, the_same_as_the_runs_across, ← endsAfter_num]
  exact APFSib.OnMarks.the_circles_end_on_marks.1 l P

theorem a_heading_turn_is_a_run (j k : Fin n) : APFSib.HeadingTurn.headTurn j k = ract [RMove.knock j, RMove.knock j, RMove.exch (Equiv.swap j k)] := by
  have r : ract [RMove.knock j, RMove.knock j, RMove.exch (Equiv.swap j k)] = D j * D j * P (Equiv.swap j k) := by simp [ract, rmat, Matrix.mul_assoc]
  rw [r]
  have dd : D j * D j * (D j * D j) = (1 : Matrix (Fin n) (Fin n) ℂ) := by
    simp only [D, diagonal_mul_diagonal]
    rw [← diagonal_one]; congr 1; funext i
    by_cases c : i = j
    · subst c; simp
    · simp [c]
  by_cases c : j = k
  · subst c
    rw [Equiv.swap_self, show P (Equiv.refl (Fin n)) = 1 from APFSib.HeadingTurn.P_one, mul_one]
    ext a b
    simp only [D, diagonal_mul_diagonal, APFSib.HeadingTurn.headTurn, of_apply, diagonal_apply]
    by_cases h : a = j
    · subst h; by_cases h' : a = b
      · subst h'; simp
      · simp [h', Ne.symm h']
    · simp [h]
  · rw [APFSib.HeadingTurn.the_exchange_of_two_rings_is_their_heading_turn_then_the_first_knocked_twice j k c, ← Matrix.mul_assoc, dd, one_mul]

/-- **7. The exchange of two data rings is their heading turn, and then the first's own line crossed twice.** All three are runs of crossings. -/
theorem end_07_the_exchange_is_the_heading_turn_and_two_crossings (j k : Fin n) (hjk : j ≠ k) :
    ∃ h : DataRun n, h.mat = APFSib.HeadingTurn.headTurn j k ∧ (h.andThen (own j 2)).mat = P (Equiv.swap j k) ∧
      ∀ x : Settled' n, data (crossed (h.lines ++ ownLine j 2) x) = fun q => data x (Equiv.swap j k q.1, q.2) := by
  obtain ⟨h, _, m, _⟩ := every_run_is_crossed [RMove.knock j, RMove.knock j, RMove.exch (Equiv.swap j k)]
  rw [← a_heading_turn_is_a_run] at m
  have o : (own j 2).mat = D j * D j := by
    rw [(DataRun.mat_of (u := own j 2) (own_line_does j 2)).1]; simp [ract, rmat, List.replicate]
  have s : (h.andThen (own j 2)).mat = P (Equiv.swap j k) := by
    rw [(mat_andThen h (own j 2)).1, m, o, APFSib.HeadingTurn.the_exchange_of_two_rings_is_their_heading_turn_then_the_first_knocked_twice j k hjk]
  refine ⟨h, m, s, fun x => phases_tell _ _ ?_⟩
  have := (h.andThen (own j 2)).mat_does x
  rw [s] at this
  refine this.trans (funext fun r => ?_)
  simp [phases, P, mulVec, dotProduct]

/-- **8. Each data ring's own line, and the heading turns, generate every complex map.** -/
theorem end_08_own_lines_and_heading_turns_generate_every_complex_map : ∃ H : Fin n × Fin n → DataRun n, (∀ p, (H p).mat = APFSib.HeadingTurn.headTurn p.1 p.2) ∧
    Algebra.adjoin ℝ ((Set.range fun r : Fin n => (own r 1).mat) ∪ Set.range fun p => (H p).mat) = ⊤ := by
  choose H hH using fun p : Fin n × Fin n => every_run_is_crossed [RMove.knock p.1, RMove.knock p.1, RMove.exch (Equiv.swap p.1 p.2)]
  have m : ∀ p, (H p).mat = APFSib.HeadingTurn.headTurn p.1 p.2 := fun p => by rw [(hH p).2.1, ← a_heading_turn_is_a_run]
  refine ⟨H, m, ?_⟩
  have o : (fun r : Fin n => (own r 1).mat) = D := funext fun r => by
    rw [(DataRun.mat_of (u := own r 1) (own_line_does r 1)).1]; simp [ract, rmat, List.replicate]
  rw [o, funext m]
  exact APFSib.HeadingTurn.the_knocks_and_heading_turns_generate_every_complex_map

theorem the_same_maps : Set.range (DataRun.matZ (n := n)) = Set.range (ractZ (n := n)) := by
  ext M; constructor
  · rintro ⟨u, rfl⟩; exact ⟨u.word, rfl⟩
  · rintro ⟨w, rfl⟩; obtain ⟨u, _, _, m⟩ := every_run_is_crossed w; exact ⟨u, m⟩

/-- a run with others before and after it -/
theorem between (s u p : DataRun n) : ((s.andThen u).andThen p).matZ = ractZ (p.word ++ u.word ++ s.word) := by
  rw [(mat_andThen _ _).2, (mat_andThen _ _).2, ractZ_append, ractZ_append, Matrix.mul_assoc]; rfl

/-- **9. K2 on whole Gaussian numbers.** Twice any of them is the number of a family of settled forms; and every clause is of runs of crossings. `s` and `p` are what is done before and
after. -/
theorem end_09_K2_on_numbers (hn : 0 < n) :
    (∀ x : Fin n → GaussianInt, ∃ F : List (Settled' n), famNum (F.map data) = fun r => 2 * ((x r : GaussianInt) : ℂ)) ∧
    (∀ X : Matrix (Fin n) (Fin n) GaussianInt, (∀ x y, scoreZ x y X = 0) ↔ X = 0) ∧
    (∀ M : Matrix (Fin n) (Fin n) GaussianInt, (2 : ℤ) • M ∈ Submodule.span ℤ (Set.range (DataRun.matZ (n := n)))) ∧
    (∀ u : DataRun n, ∃ v : DataRun n, (∀ x : Settled' n, crossed v.lines (crossed u.lines x) = x) ∧ v.matZ = u.matZᴴ) ∧
    (∀ c : GaussianInt, c ≠ 0 → ∀ (x : Fin n → GaussianInt) (E : Matrix (Fin n) (Fin n) GaussianInt), readQ (c • x) E = readQ x E) ∧
    (∀ u u' : DataRun n, (∀ x E, readZ (u.matZ *ᵥ x) E = readZ (u'.matZ *ᵥ x) E) ↔ ∃ c : GaussianInt, star c * c = 1 ∧ u.matZ = c • u'.matZ) ∧
    (∀ E : Matrix (Fin n) (Fin n) GaussianInt, Eᴴ = E → (∀ x, readZ x E = sizeZ x) → E = 1) ∧
    (∀ x : Fin n → GaussianInt, x ≠ 0 → readQ x 1 = 1) ∧
    (∀ (E : Matrix (Fin n) (Fin n) GaussianInt) (t : ℤ), ∀ x : Fin n → GaussianInt, readZ ((⟨0, 1⟩ : GaussianInt) • x) E = t ↔ readZ x E = t) ∧
    (∀ A : Matrix (Fin n) (Fin n) GaussianInt, (A.map GaussianInt.toComplex).PosSemidef ↔ Aᴴ = A ∧ ∀ x, 0 ≤ readZ x A) ∧
    (∀ E : Matrix (Fin n) (Fin n) GaussianInt, Eᴴ = E → (∀ x, 0 ≤ readZ x E ∧ readZ x E ≤ sizeZ x) →
      (E.map GaussianInt.toComplex).PosSemidef ∧ ((1 - E).map GaussianInt.toComplex).PosSemidef) ∧
    (∀ (s : Finset ℕ) (E : ℕ → Matrix (Fin n) (Fin n) GaussianInt), (∀ k ∈ s, (E k)ᴴ = E k) → ∑ k ∈ s, E k = 1 → (∀ k ∈ s, ∀ x, 0 ≤ readZ x (E k)) →
      ∀ k ∈ s, ((E k).map GaussianInt.toComplex).PosSemidef ∧ ((1 - E k).map GaussianInt.toComplex).PosSemidef) ∧
    -- clause 5, any preparations and readouts
    (∀ (X0 : Set (Fin n → GaussianInt)) (E0 : Set (Matrix (Fin n) (Fin n) GaussianInt)) (u u' : DataRun n),
      (∀ s p : DataRun n, ∀ x ∈ X0, ∀ E ∈ E0, readZ (((s.andThen u).andThen p).matZ *ᵥ x) E = readZ (((s.andThen u').andThen p).matZ *ᵥ x) E) →
      ∀ a b s p : DataRun n, ∀ x ∈ X0, ∀ E ∈ E0,
        readZ (((s.andThen ((a.andThen u).andThen b)).andThen p).matZ *ᵥ x) E = readZ (((s.andThen ((a.andThen u').andThen b)).andThen p).matZ *ᵥ x) E) ∧
    -- clause 5, any two-ended scores
    (∀ (X0 Y0 : Set (Fin n → GaussianInt)) (u u' : DataRun n),
      (∀ s p : DataRun n, ∀ x ∈ X0, ∀ y ∈ Y0, scoreZ x y ((s.andThen u).andThen p).matZ = scoreZ x y ((s.andThen u').andThen p).matZ) →
      ∀ a b s p : DataRun n, ∀ x ∈ X0, ∀ y ∈ Y0,
        scoreZ x y ((s.andThen ((a.andThen u).andThen b)).andThen p).matZ = scoreZ x y ((s.andThen ((a.andThen u').andThen b)).andThen p).matZ) ∧
    -- what the completed experiments give back
    (∀ u u' : DataRun n, (∀ (s p : DataRun n) (x : Fin n → GaussianInt) E, readZ (((s.andThen u).andThen p).matZ *ᵥ x) E = readZ (((s.andThen u').andThen p).matZ *ᵥ x) E) ↔
      ∀ x E, readZ (u.matZ *ᵥ x) E = readZ (u'.matZ *ᵥ x) E) ∧
    (∀ u u' : DataRun n, (∀ (s p : DataRun n) (x y : Fin n → GaussianInt), scoreZ x y ((s.andThen u).andThen p).matZ = scoreZ x y ((s.andThen u').andThen p).matZ) ↔ u.matZ = u'.matZ) ∧
    -- the null ideal
    (∀ X : Matrix (Fin n) (Fin n) GaussianInt,
      X ∈ Submodule.span ℤ {D | ∃ u u' : DataRun n, (∀ x E, readZ (u.matZ *ᵥ x) E = readZ (u'.matZ *ᵥ x) E) ∧ D = u.matZ - u'.matZ} ↔
        ∃ Y ∈ Submodule.span ℤ (Set.range (DataRun.matZ (n := n))), X = (⟨1, -1⟩ : GaussianInt) • Y) := by
  obtain ⟨fam, ⟨⟨r1, r2, _, r4⟩, told, c6, c7, c8, c9, c10, c11⟩, _, _, back, eq, nul⟩ := APFSib.OnMarks.the_K2_ends_on_numbers_of_drawn_families hn
  have assoc : ∀ a b s p u : DataRun n, ((s.andThen ((a.andThen u).andThen b)).andThen p).matZ = (((s.andThen a).andThen u).andThen (b.andThen p)).matZ := fun a b s p u => by
    simp only [(mat_andThen _ _).2, Matrix.mul_assoc]
  refine ⟨fun x => ?_, r1, fun M => by rw [the_same_maps]; exact r2 M, fun u => ?_, r4, fun u u' => told _ _, c6, c7, c8, c9, c10, c11, fun X0 E0 u u' h a b s p x hx E hE => ?_,
    fun X0 Y0 u u' h a b s p x hx y hy => ?_, fun u u' => ⟨fun h x E => ?_, fun h s p x E => ?_⟩, fun u u' => ⟨fun h => ?_, fun h s p x y => ?_⟩, fun X => ?_⟩
  · obtain ⟨F, hF⟩ := fam x
    choose f hf using fun o : Outs n => data_reads_anything o
    refine ⟨F.map fun c => f (APFSib.OnMarks.outsAt c), ?_⟩
    rw [List.map_map, show data ∘ (fun c => f (APFSib.OnMarks.outsAt c)) = APFSib.OnMarks.outsAt from funext fun c => hf _]; exact hF
  · obtain ⟨v, b, _, m⟩ := every_run_goes_back u; exact ⟨v, fun x => (b x).1, m⟩
  · rw [assoc, assoc]; exact h _ _ x hx E hE
  · rw [assoc, assoc]; exact h _ _ x hx y hy
  · have := h nothing nothing x E
    simpa only [(mat_andThen _ _).2, mat_nothing.2, Matrix.one_mul, Matrix.mul_one] using this
  · rw [between, between]; exact (back u.word u'.word).2 h p.word s.word x E
  · refine (eq u.word u'.word).1 fun s p x y => ?_
    obtain ⟨s', _, _, ms⟩ := every_run_is_crossed s
    obtain ⟨p', _, _, mp⟩ := every_run_is_crossed p
    have := h p' s' x y
    simp only [(mat_andThen _ _).2, ms, mp] at this
    have e : ∀ v : DataRun n, ractZ v.word = v.matZ := fun _ => rfl
    simpa only [ractZ_append, Matrix.mul_assoc, e] using this
  · simp only [(mat_andThen _ _).2, h]
  · rw [the_same_maps, ← nul X]
    have : {D | ∃ u u' : DataRun n, (∀ x E, readZ (u.matZ *ᵥ x) E = readZ (u'.matZ *ᵥ x) E) ∧ D = u.matZ - u'.matZ} =
        {D | ∃ w w' : List (RMove n), (∀ x E, readZ (ractZ w *ᵥ x) E = readZ (ractZ w' *ᵥ x) E) ∧ D = ractZ w - ractZ w'} := by
      ext D; constructor
      · rintro ⟨u, u', h, e⟩; exact ⟨u.word, u'.word, h, e⟩
      · rintro ⟨w, w', h, e⟩
        obtain ⟨u, _, _, m⟩ := every_run_is_crossed w; obtain ⟨u', _, _, m'⟩ := every_run_is_crossed w'
        exact ⟨u, u', by rw [m, m']; exact h, by rw [m, m']; exact e⟩
    rw [this]

/-- **10. K2 read on the raw form's two sides.** -/
theorem end_10_K2_read_on_S (hn : 0 < n) :
    (∀ x : ℤ × ℤ, gaussOf (APFOccupant.StripForm.round x) = ⟨0, 1⟩ * gaussOf x) ∧
    (∀ (u : DataRun n) (x : Fin n → ℤ × ℤ), gaussN (sRun u.word x) = u.matZ *ᵥ gaussN x) ∧
    Function.Bijective (gaussN (n := n)) ∧
    (∀ u u' : DataRun n, (∀ x E, readS (sRun u.word x) E = readS (sRun u'.word x) E) ↔ ∃ c : GaussianInt, star c * c = 1 ∧ u.matZ = c • u'.matZ) ∧
    (∀ E : Matrix (Fin n) (Fin n) GaussianInt, Eᴴ = E → (∀ x, readS x E = readS x 1) → E = 1) ∧
    (∀ A : Matrix (Fin n) (Fin n) GaussianInt, (A.map GaussianInt.toComplex).PosSemidef ↔ Aᴴ = A ∧ ∀ x, 0 ≤ readS x A) := by
  obtain ⟨a, b, c, d, e, f⟩ := the_K2_ends_read_on_S hn
  exact ⟨a, fun u x => b _ x, c, fun u u' => d _ _, e, f⟩

open APFSib.K1OnTallies in
/-- **11. K1 on tallies,** the classes and the completed scores those of runs of crossings. -/
theorem end_11_K1_on_tallies (r : Fin n) :
    IsBilinear (scoreT (n := n)) ∧ IsNondegenerate (scoreT (n := n)) ∧ FaithfulNonnegDiagonal (scoreT (n := n)) (LinearEquiv.refl ℝ (Fin n → ℂ)) ∧
    Linearizes (fun v w : DataRun n => (wordScoreZ r v.word w.word : ℝ)) (fun v => classT r v.word) (fun w => classT r w.word) (scoreT (n := n)) ∧
    Submodule.span ℝ (Set.range fun w : DataRun n => classT r w.word) = ⊤ ∧
    (∀ e p : Fin n → ℂ, acrossKnockT e p = - acrossKnockT p e) ∧
    (∀ e p : Fin n → ℂ, star e ⬝ᵥ p = (scoreT e p : ℂ) - Complex.I * acrossKnockT e p) ∧
    (∀ x y : Fin n → GaussianInt, scoreT (fun i => GaussianInt.toComplex (y i)) (fun i => GaussianInt.toComplex (x i)) = (scoreZ x y 1 : ℝ)) := by
  obtain ⟨a, b, c, d, e, f, g, h⟩ := the_K1_end_on_tallies r
  refine ⟨a, b, c, fun v w => d v.word w.word, ?_, f, g, h⟩
  rw [← e]; congr 1; ext z; constructor
  · rintro ⟨u, rfl⟩; exact ⟨u.word, rfl⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨u, _, _, m⟩ := every_run_is_crossed w
    exact ⟨u, funext fun i => by show GaussianInt.toComplex ((ractZ u.word *ᵥ _) i) = GaussianInt.toComplex ((ractZ w *ᵥ _) i); rw [show ractZ u.word = ractZ w from m]⟩

theorem act_goes_by_the_numbers (N L : ℕ) {E E' : Event n} (h : E.map APFSib.K2OnTheOccupant.runNum = E'.map APFSib.K2OnTheOccupant.runNum) : actOf N L E = actOf N L E' := by
  have c : ∀ E : Event n, E.map (fun S => conjBy (APFSib.K2OnTheOccupant.runNum S)) = (E.map APFSib.K2OnTheOccupant.runNum).map conjBy := fun E => by rw [List.map_map]; rfl
  rw [actOf, actOf, c, c, h]

theorem share_goes_by_the_numbers (e : ℝ) {T : Outs n → List (Hold n)} (hT : ∀ o, Tests (T o) o) (L : ℕ) (P : List (Outs n)) {S S' : List (List (RMove n))}
    (h : APFSib.K2OnTheOccupant.runNum S = APFSib.K2OnTheOccupant.runNum S') : APFBuilder.AddedUp.shareAt e T L P S = APFBuilder.AddedUp.shareAt e T L P S' := by
  rw [APFBuilder.AddedUp.shareAt, APFBuilder.AddedUp.shareAt, APFBuilder.AddedUp.paidAt_eq e T hT L P S, APFBuilder.AddedUp.paidAt_eq e T hT L P S', h]

open APFBuilder.Derived658 APFSib.Place in
/-- **12. The older K5 end, on two data rings.** The turn onto the next axis, what keeps the part on one side, the common knock and the three questions are runs of crossings. -/
theorem end_12_the_older_K5_on_two_data_rings (e : ℝ) (he : 0 < e) (T : Outs 2 → DataRun 2) (hT : MarksAll T) :
    ∃ (relay : List (DataRun 2)) (side : Bool → List (DataRun 2)) (axis : Fin 3 → DataRun 2), relay.length = 2 ∧ (∀ s, (side s).length = 2) ∧
    ((relay.map DataRun.mat).sum = relayM ∧ (∀ s, ((side s).map DataRun.mat).sum = (2 : ℂ) • sideM s) ∧ (allOnce 2).mat = Complex.I • 1) ∧
    (∀ (S : List (DataRun 2)) (P : List (Outs 2)), ray (takenBy S P) = (S.map DataRun.mat).sum * ray P * (S.map DataRun.mat).sumᴴ) ∧
    ((∀ Z, (actBy 2 1 [relay] Z).trace = Z.trace) ∧ (∀ Z, (actBy 1 2 [side true, side false] Z).trace = Z.trace) ∧ (∀ Z, actBy 1 1 [[allOnce 2]] Z = Z) ∧
      ∀ (N L : ℕ) (E : List (List (DataRun 2))), CompletelyPositive (actBy N L E)) ∧
    ((∀ k, (axis k).mat = axisM k) ∧
      (relayMᴴ * axisM 0 * relayM = (2 : ℂ) • axisM 1 ∧ relayMᴴ * axisM 1 * relayM = (2 : ℂ) • axisM 2 ∧ relayMᴴ * axisM 2 * relayM = (2 : ℂ) • axisM 0) ∧
      ∀ j k, j ≠ k → axisM j * axisM k = -(axisM k * axisM j)) ∧
    (∀ (P P' : List (Outs 2)) (c : ℝ), 0 < c → ray P' = (c : ℂ) • ray P → ∀ L (S : List (DataRun 2)), shareBy e T L P' S = shareBy e T L P S) ∧
    ∀ P P' : Prep 2, (∀ k, shareBy e T 1 P.1 [axis k] = shareBy e T 1 P'.1 [axis k]) ↔ ∀ L (S : List (DataRun 2)), shareBy e T L P.1 S = shareBy e T L P'.1 S := by
  have ht := they_test hT
  obtain ⟨⟨a1, a2, a3⟩, b, ⟨c1, c2, c3, c4⟩, ⟨d1, d2, d3⟩, f, g⟩ := APFBuilder.AddedUp.the_older_K5_end_on_two_held_rings e he (testsOf T) ht
  obtain ⟨relay, l1, m1⟩ := merged_are_crossed relayRuns
  choose side l2 m2 using fun s => merged_are_crossed (sideRuns s)
  choose axis hx using fun k => every_run_is_crossed (axisRun k)
  have ax : ∀ k, APFSib.K2OnTheOccupant.runNum (words [axis k]) = APFSib.K2OnTheOccupant.runNum [axisRun k] := fun k => by
    rw [number_of_merged]; simp [APFSib.K2OnTheOccupant.runNum, (hx k).2.1]
  have both : APFSib.K2OnTheOccupant.runNum (words [allOnce 2]) = APFSib.K2OnTheOccupant.runNum bothKnocked := by
    rw [number_of_merged, a3]; simp [all_once_is_the_common_knock.1]
  refine ⟨relay, side, axis, l1, fun s => by rw [l2]; rfl, ⟨by rw [← number_of_merged, m1, a1], fun s => by rw [← number_of_merged, m2, a2], all_once_is_the_common_knock.1⟩,
    fun S P => by rw [← number_of_merged]; exact b (words S) P, ⟨fun Z => ?_, fun Z => ?_, fun Z => ?_, fun N L E => c4 N L _⟩, ⟨fun k => by rw [(hx k).2.1]; exact d1 k, d2, d3⟩,
    fun P P' c hc h L S => f P P' c hc h L (words S), fun P P' => ⟨fun h L S => ?_, fun h k => h 1 _⟩⟩
  · rw [actBy, act_goes_by_the_numbers (E' := [relayRuns]) 2 1 (by simp [m1])]; exact c1 Z
  · rw [actBy, act_goes_by_the_numbers (E' := [sideRuns true, sideRuns false]) 1 2 (by simp [m2])]; exact c2 Z
  · rw [actBy, act_goes_by_the_numbers (E' := [bothKnocked]) 1 1 (by simp [both])]; exact c3 Z
  · refine (g P P').1 (fun k => ?_) L (words S)
    rw [← share_goes_by_the_numbers e ht 1 P.1 (ax k), ← share_goes_by_the_numbers e ht 1 P'.1 (ax k)]; exact h k

/-- **13. The far end on the data rings.** What runs of crossings generate is every complex map. The occupant's fragment has the far end's sound form, its effects are exactly the
positive contractions, and every family of them that sums to the unit is one of its measurements. -/
theorem end_13_the_far_end (hn : 0 < n) :
    Algebra.adjoin ℝ (Set.range (DataRun.mat (n := n))) = Gen n ∧ APFTarget.SoundTarget (APFSib.TheFarEndAtTheEnds.occupantFragment n) ∧
      (∀ E : Matrix (Fin n) (Fin n) ℂ, (∃ x : APFSib.TheFarEndAtTheEnds.OccEf n, x.1 = E) ↔ APFTarget.PosContraction E) ∧
      (∀ (k : ℕ) (Es : Fin k → Matrix (Fin n) (Fin n) ℂ), (∀ i, APFTarget.PosContraction (Es i)) → ∑ i, Es i = 1 →
        ∃ (m : APFSib.TheFarEndAtTheEnds.OccMs n) (σ : Fin m.1 ≃ Fin k), ∀ o, (m.2.1 o).1 = Es (σ o)) := by
  refine ⟨?_, APFSib.TheFarEndAtTheEnds.the_far_end_at_the_ends_of_record_on_n_rings hn⟩
  obtain ⟨H, _, top⟩ := end_08_own_lines_and_heading_turns_generate_every_complex_map (n := n)
  rw [the_ring_words_generate_every_complex_map, eq_top_iff, ← top]
  refine Algebra.adjoin_mono ?_
  rintro M (⟨r, rfl⟩ | ⟨p, rfl⟩); exacts [⟨_, rfl⟩, ⟨_, rfl⟩]

/-- **14. The occupant's fragment, with runs of crossings for its processes,** meets items (i) to (iv) and (vi). -/
theorem end_14_the_fragment_with_runs_of_crossings : ∃ R : APFTarget.SoundRep (APFSib.TheFarEndAtTheEnds.occupantFragment n), APFTarget.ProcessRep R (crossingProcesses n) := by
  obtain ⟨R, h⟩ := APFSib.TheFarEndAtTheEnds.the_occupants_fragment_with_its_runs_meets_items_i_to_iv_and_vi (n := n)
  exact ⟨R, fun u => h u.word⟩

/-- **K1 to K5 and the closing theorem are on the same form** (`Holds.lean`, this morning): the same settled forms, read the same way -/
theorem the_other_six_are_on_the_same_form (n : ℕ) : byCrossings.X n = Settled' n ∧ ∀ x : Settled' n, data x = readAgainst (byCrossings.outs n x) := ⟨rfl, fun _ => rfl⟩

end APFSib.DrawnOccupant
