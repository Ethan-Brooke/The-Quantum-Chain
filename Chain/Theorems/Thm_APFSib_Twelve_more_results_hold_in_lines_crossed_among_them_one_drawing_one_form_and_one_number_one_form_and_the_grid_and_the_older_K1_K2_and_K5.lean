/-
name: APFSib_Twelve_more_results_hold_in_lines_crossed_among_them_one_drawing_one_form_and_one_number_one_form_and_the_grid_and_the_older_K1_K2_and_K5
title: Twelve more results hold in lines crossed among them one drawing one form and one number one form and the grid and the older K1 K2 and K5
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 The numbers in the names, r01 and r03 to r12, are those of the list of twenty.
 Proved here: left_eq, oneFormed_iff, r03_one_number_one_form, r01_one_drawing_one_form, r04_the_places_are_the_grid, r05_the_fields_end, r06_the_circles_end, reads_a_heading_turn, r07_the_exchange_is_the_heading_turn_and_two_crossings, r08_own_lines_and_heading_turns_generate_every_complex_map, phZ_is, numberZ_is, wholes_eq, r09_K2_on_numbers, sides_number, r10_K2_read_on_S, r11_K1_on_tallies, act_by, share_by, r12_the_older_K5_on_two_data_rings, runs_generate, toOld_is, toNew, does_unitary.
note: The scope, in the words the author approved (record 283, Auditor 328): "We work in one example. At each occupied width we start Spencer-Brown's eight-mark modulators settled, with a reference ring beside the data rings and two wired movers. We cross selected lines in four stages per line, settling after each stage. A whole action acts on the full form. To act on the data we use completed lists that bring the reference back to its initial reading from every settled start. We read gates 3 and 7 against the reference. Every data action we use is available in this way. For a fixed start the resulting data determine every settled mark, including those of the reference and the movers. We apply the book rule once to a completed action. In this example we assign that action no record. From an empty book it is available and leaves the book empty. A positive draw leaves the rings alone and uses its listed record. We count each distinct output drawn anywhere in the whole history once, at ε. We keep the original B06 occupant, the entire task, the original joint protocol and its admission, the capacity bound, and the stated family score. A continuation must execute from the reached state and fit together with what was already spent. This says how the example is built. We make no claim about who chooses the lines, what an outside controller records or costs, or what may be seen during a crossing. Record 193 remains for the broader claim about holds of a context." That a completed action is assigned no record is a choice of the example, and is not derived from B06 (Auditor 328A). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_OneFormDrawnAHeadingTurnWholeNumbersAndEventsInLinesCrossed
import Theorems.Thm_APFSib_Every_state_and_every_measurement_of_the_drawn_form_is_had_from_families_and_events_of_crossings_and_two_states_kept_apart_go_together
import Theorems.Thm_APFSib_The_drawn_form_gives_a_sound_form_where_every_change_is_had_and_every_channel_is_approached_and_the_two_members_compose
import Theorems.Thm_APFSib_The_closing_theorem_holds_in_lines_crossed_and_its_six_items_hold_together_on_one_choice_of_tests
import Definitions.Def_APFSib_StatesQuestionsMeasurementsAndChangesMadeOfCrossings
import Definitions.Def_APFSib_TheFragmentMadeOfTheDrawnFormAndItsTwoMembersTogether
import Definitions.Def_APFSib_WhatTheClosingTheoremSaysOfTheDrawnFormInLinesCrossed

set_option autoImplicit false

namespace APFSib.Lines

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish

open APFSib.HeldRingWorld hiding D

open APFBuilder.OccupantRebuilt APFSib.K1Experiments APFSib.K1FromTheTable Matrix APFSib.K2OnTallies

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike through

open APFSib.K2FixedClose hiding paidAt paidAt_eq shareAt

open APFSib.K5OnTheOccupant APFSib.DrawnOccupant APFMark.Inside APFBuilder.FamiliesAsForms APFBuilder.Derived662 APFBuilder.Derived661

open scoped ComplexOrder

variable {n : ℕ} {eps : ℝ} {T : Outs n → DataRun n}

theorem left_eq (T : Outs n → DataRun n) (A S : List (DataRun n)) (L : ℕ) (h : 1 ≤ L ∧ (words S).length ≤ L) (P : Fam n) :
    left T A S L P = asked (testsOf T) ⟨(words A, L, words S), h⟩ (P.map data) := by
  have ref : ∀ (e : Outs n) (Q : Fam n), ((List.replicate L (nothing : DataRun n)).flatMap fun u => Q.map fun x => data (crossed (T e).lines (crossed u.lines x))) =
      (reference n L).flatMap fun w => (Q.map data).map (doneTo (holdsOf w ++ testsOf T e)) := fun e Q => by
    simp only [reference, List.flatMap_replicate, List.map_map]
    congr 2
    exact List.map_congr_left fun x _ => (T e).does x
  simp only [left, asked, endsOf, ← data_after, List.flatMap_map, List.flatMap_append]
  refine List.flatMap_congr fun e _ => ?_
  rw [ref]; congr 1
  simp only [words, List.flatMap_map, List.map_map]
  exact List.flatMap_congr fun u _ => List.map_congr_left fun x _ => by
    show _ = doneTo _ (data x)
    rw [what_is_read_at_the_end, crossed_append]

theorem oneFormed_iff (T : Outs n → DataRun n) (P P' : Fam n) : OneFormed T P P' ↔ OneFormBy T (P.map data) (P'.map data) := by
  have l : ∀ S : List (DataRun n), (words S).length = S.length := fun S => by simp [words]
  refine ⟨fun h A S L c => ?_, fun h A S L c => ?_⟩
  · rw [← left_eq, ← left_eq]; exact h A S L (by rw [← l]; exact c)
  · rw [left_eq T A S L (by rw [l]; exact c), left_eq T A S L (by rw [l]; exact c)]; exact h A S L _

/-- **3. One number, one form;** and families of one form have every reading of the one number alike. -/
theorem r03_one_number_one_form (T : Outs n → DataRun n) (hT : MarksAll T) (F F' : Finset (Settled' n)) :
    (numberBy F = numberBy F' → OneFormed T F.toList F'.toList) ∧
    (OneFormed T F.toList F'.toList → ∀ A : Matrix (Fin n) (Fin n) GaussianInt, Aᴴ = A →
      twoEnded (number F.toList) (number F.toList) (A.map GaussianInt.toComplex) = twoEnded (number F'.toList) (number F'.toList) (A.map GaussianInt.toComplex)) := by
  rw [oneFormed_iff]; exact end_03_one_number_one_form T hT F F'

/-- **1. One drawing, one form.** -/
theorem r01_one_drawing_one_form (T : Outs n → DataRun n) (hT : MarksAll T) (F F' : Finset (Settled' n)) (h : drawingBy F = drawingBy F') : OneFormed T F.toList F'.toList :=
  (oneFormed_iff T _ _).2 (end_01_one_drawing_one_form T hT F F' h)

variable {d : ℕ}

/-- **4. The places are the grid.** -/
theorem r04_the_places_are_the_grid (T : Outs (d + 1) → DataRun (d + 1)) (hT : MarksAll T) (Made : List (Fin d × Bool) → Prop) (hM0 : Made []) (hMt : ∀ h w, Made (h :: w) → Made w) :
    (∀ h w w', place T w = place T w' → place T (h :: w) = place T (h :: w')) ∧
    ∃ E : {p : Quot (OneFormed T) // ∃ w, Made w ∧ place T w = p} → (Fin d → ℤ), Function.Injective E ∧ E ⟨place T [], [], hM0, rfl⟩ = 0 ∧
      (∀ w (hw : Made w), E ⟨place T w, w, hw, rfl⟩ = steps w) ∧
      (∀ (h : Fin d × Bool) w (hw : Made (h :: w)),
        E ⟨place T (h :: w), h :: w, hw, rfl⟩ = (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + E ⟨place T w, w, hMt h w hw, rfl⟩) ∧
      ∀ v, (∃ p, E p = v) ↔ ∃ w, Made w ∧ steps w = v := by
  obtain ⟨a, E, e1, e2, e3, e4, e5⟩ := end_04_the_places_are_the_grid T hT Made hM0 hMt
  have eqv := APFBuilder.AddedUp.one_form_is_an_equivalence (testsOf T)
  rw [← one_form_by_crossings hT] at eqv
  let f : Quot (OneFormed T) → Quot (OneFormBy T) := Quot.map (List.map data) fun P P' h => (oneFormed_iff T P P').1 h
  have fi : Function.Injective f := fun p q => Quot.induction_on₂ p q fun P P' h => Quot.sound ((oneFormed_iff T P P').2 (eqv.eqvGen_iff.1 (Quot.eqvGen_exact h)))
  have fp : ∀ w, f (place T w) = placeBy T w := fun w => by
    show Quot.mk _ (((marksOf w).map restOf).map data) = Quot.mk _ (marksOf w)
    rw [List.map_map]; exact congrArg _ ((List.map_congr_left fun o _ => data_restOf o).trans (List.map_id _))
  let g : {p : Quot (OneFormed T) // ∃ w, Made w ∧ place T w = p} → {p : Quot (OneFormBy T) // ∃ w, Made w ∧ placeBy T w = p} := fun p => ⟨f p.1, by
    obtain ⟨w, h, e⟩ := p.2; exact ⟨w, h, by rw [← fp, e]⟩⟩
  have gw : ∀ w (hw : Made w), g ⟨place T w, w, hw, rfl⟩ = ⟨placeBy T w, w, hw, rfl⟩ := fun w hw => Subtype.ext (fp w)
  refine ⟨fun h w w' e => fi (by rw [fp, fp]; exact a h w w' (by rw [← fp, ← fp, e])), fun p => E (g p), fun p q h => Subtype.ext (fi (congrArg Subtype.val (e1 h))), ?_, fun w hw => ?_, fun h w hw => ?_, fun v => ?_⟩
  · show E (g _) = 0; rw [gw _ hM0]; exact e2
  · show E (g _) = _; rw [gw w hw]; exact e3 w hw
  · show E (g _) = _ + E (g _); rw [gw _ hw, gw w (hMt h w hw)]; exact e4 h w hw
  · rw [← e5 v]
    refine ⟨fun ⟨p, h⟩ => ⟨g p, h⟩, fun ⟨⟨p, w, hw, e⟩, h⟩ => ⟨⟨place T w, w, hw, rfl⟩, ?_⟩⟩
    subst e; show E (g _) = v; rw [gw w hw]; exact h

/-- **5. The field's end.** A family at each point. Each data ring's line crossed once, at every point, turns its number by a quarter, and no question sees it. -/
theorem r05_the_fields_end (T : Outs n → DataRun n) (hT : MarksAll T) {Pt : Type*} (F : Pt → Fam n) :
    (∀ p, number (after [knock n] (F p)) = Complex.I • number (F p)) ∧ ∀ p L (S : List (DataRun n)), shareOne eps T L (after [knock n] (F p)) S = shareOne eps T L (F p) S := by
  obtain ⟨a, b⟩ := end_05_the_fields_end eps T hT fun p => (F p).map data
  refine ⟨fun p => ?_, fun p L S => ?_⟩
  · rw [number, data_after]; exact a p
  · rw [shareOne_eq hT, shareOne_eq hT, data_after]; exact b p L S

open APFOccupant.Crossings in
/-- **6. The circle's end.** To pass a link by crossings multiplies the number of what passes by the link's number, and the turns so made fill the circle to any fineness. -/
theorem r06_the_circles_end :
    (∀ (l : List MarkRing) (P : Fam 1), number (after (throughLink l) P) = ((APFSib.OnMarks.crossingOf l 1 : GaussianInt) : ℂ) • number P) ∧
    ∀ σ : GaussianInt →+* GaussianInt, DenseRange (fun w : List (List MarkRing × Bool) => turnOf (APFOccupant.Crossings.runNum APFSib.OnMarks.crossingOf σ w)) :=
  ⟨fun l P => by rw [number, data_after]; exact end_06_the_circles_end.1 l (P.map data), end_06_the_circles_end.2⟩

theorem reads_a_heading_turn {j k : Fin n} (hjk : j ≠ k) {h : DataRun n} (m : h.mat = APFSib.HeadingTurn.headTurn j k) : IsHeadingTurn j k h := by
  have t : ∀ a b c d : Bool, (ph a b = ph c d → a = c ∧ b = d) ∧ (ph a b = -ph c d → a = !c ∧ b = !d) := by
    intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> simp [ph, Complex.ext_iff] <;> norm_num
  intro x b
  have go := h.mat_does x
  rw [m] at go
  have e : ∀ r, phases (data (crossed h.lines x)) r = if r = j then -phases (data x) k else if r = k then phases (data x) j else phases (data x) r := fun r => by
    rw [go]
    simp only [mulVec, dotProduct, APFSib.HeadingTurn.headTurn, of_apply]
    by_cases h1 : r = j
    · subst h1; rw [Finset.sum_eq_single k (fun b _ hb => by simp [hb, hjk]) (by simp)]; simp
    · by_cases h2 : r = k
      · subst h2; rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb, h1]) (by simp)]; simp [h1]
      · rw [Finset.sum_eq_single r (fun b _ hb => by simp [h1, h2, Ne.symm hb]) (by simp)]; simp [h1, h2]
  have ej := e j; have ek := e k
  simp only [if_true, if_neg hjk.symm] at ej ek
  refine ⟨?_, ?_, fun r h1 h2 => ?_⟩
  · have := (t _ _ _ _).2 ej; cases b; exacts [this.1, this.2]
  · have := (t _ _ _ _).1 ek; cases b; exacts [this.1, this.2]
  · have er := e r; rw [if_neg h1, if_neg h2] at er
    have := (t _ _ _ _).1 er; cases b; exacts [this.1, this.2]

/-- **7. The exchange of two data rings is their heading turn, and then the first's own line crossed twice.** All by what is read -/
theorem r07_the_exchange_is_the_heading_turn_and_two_crossings (j k : Fin n) (hjk : j ≠ k) :
    ∃ h : DataRun n, IsHeadingTurn j k h ∧ ∀ x : Settled' n, data (crossed (h.lines ++ ownLine j 2) x) = fun q => data x (Equiv.swap j k q.1, q.2) := by
  obtain ⟨h, m, _, r⟩ := end_07_the_exchange_is_the_heading_turn_and_two_crossings j k hjk
  exact ⟨h, reads_a_heading_turn hjk m, r⟩

/-- **8. Each data ring's own line, and the heading turns, generate every complex map.** -/
theorem r08_own_lines_and_heading_turns_generate_every_complex_map : ∃ H : Fin n × Fin n → DataRun n, (∀ j k, j ≠ k → IsHeadingTurn j k (H (j, k))) ∧
    Algebra.adjoin ℝ ((Set.range fun r : Fin n => does (DrawnOccupant.own r 1)) ∪ {M | ∃ j k, j ≠ k ∧ does (H (j, k)) = M}) = ⊤ := by
  obtain ⟨H, h, top⟩ := end_08_own_lines_and_heading_turns_generate_every_complex_map (n := n)
  refine ⟨H, fun j k hjk => reads_a_heading_turn hjk (h (j, k)), ?_⟩
  rw [eq_top_iff, ← top]
  refine Algebra.adjoin_le ?_
  rintro _ (⟨r, rfl⟩ | ⟨⟨j, k⟩, rfl⟩)
  · exact Algebra.subset_adjoin (.inl ⟨r, does_eq _⟩)
  · by_cases hjk : j = k
    · -- a ring's heading turn with itself is its own line crossed twice
      subst hjk
      have : (H (j, j)).mat = does (DrawnOccupant.own j 1) * does (DrawnOccupant.own j 1) := by
        rw [h, does_eq, (DataRun.mat_of (u := DrawnOccupant.own j 1) (own_line_does j 1)).1]
        ext a b
        simp only [APFSib.HeadingTurn.headTurn, of_apply, ract, rmat, List.replicate, mul_one, D, diagonal_mul_diagonal, diagonal_apply]
        by_cases h1 : a = j
        · subst h1; by_cases h2 : a = b
          · subst h2; simp
          · simp [h2, Ne.symm h2]
        · by_cases h2 : a = b
          · subst h2; simp [h1]
          · simp [h1, h2]
      rw [show (fun p => (H p).mat) (j, j) = (H (j, j)).mat from rfl, this]
      exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (.inl ⟨j, rfl⟩)) (Algebra.subset_adjoin (.inl ⟨j, rfl⟩))
    · exact Algebra.subset_adjoin (.inr ⟨j, k, hjk, does_eq _⟩)

theorem phZ_is (a b : Bool) : ((phZ a b : GaussianInt) : ℂ) = ph a b := by cases a <;> cases b <;> simp [phZ, ph, GaussianInt.toComplex_def]

theorem numberZ_is (P : Fam n) (a : Fin n) : ((numberZ P a : GaussianInt) : ℂ) = number P a := by
  induction P with
  | nil => simp [numberZ, number, famNum]
  | cons x P ih =>
    have b : number (x :: P) a = phases (data x) a + number P a := by simp [number, famNum]
    have c : numberZ (x :: P) a = phZ (data x (a, false)) (data x (a, true)) + numberZ P a := by simp [numberZ]
    rw [b, c, map_add, ih, phZ_is]; rfl

theorem wholes_eq (u : DataRun n) : wholes u = u.matZ := by
  ext1 a r
  have e : numberZ (after [u] (alone r)) a = -2 * u.matZ a r := by
    apply GaussianInt.toComplex_injective
    rw [numberZ_is, number_after_one, number_alone, map_mul, show ((u.matZ a r : GaussianInt) : ℂ) = u.mat a r from congrFun (congrFun (ractZ_map u.word) a) r]
    simp [mulVec, dotProduct_single, map_ofNat, mul_comm]
  show (⟨_, _⟩ : GaussianInt) = _
  rw [e]
  have h : (-2 * u.matZ a r) = ⟨-2 * (u.matZ a r).re, -2 * (u.matZ a r).im⟩ := by
    ext <;> simp
  rw [h]
  ext <;> simp <;> omega

/-- **9. K2 on numbers.** -/
theorem r09_K2_on_numbers (hn : 0 < n) :
    (∀ x : Fin n → GaussianInt, ∃ F : Fam n, number F = fun r => 2 * ((x r : GaussianInt) : ℂ)) ∧
    (∀ X : Matrix (Fin n) (Fin n) GaussianInt, (∀ x y, scoreZ x y X = 0) ↔ X = 0) ∧
    (∀ M : Matrix (Fin n) (Fin n) GaussianInt, (2 : ℤ) • M ∈ Submodule.span ℤ (Set.range (wholes (n := n)))) ∧
    (∀ u : DataRun n, ∃ v : DataRun n, (∀ x : Settled' n, crossed v.lines (crossed u.lines x) = x) ∧ wholes v = (wholes u)ᴴ) ∧
    (∀ c : GaussianInt, c ≠ 0 → ∀ (x : Fin n → GaussianInt) (E : Matrix (Fin n) (Fin n) GaussianInt), readQ (c • x) E = readQ x E) ∧
    (∀ u u' : DataRun n, (∀ x E, readZ (wholes u *ᵥ x) E = readZ (wholes u' *ᵥ x) E) ↔ ∃ c : GaussianInt, star c * c = 1 ∧ wholes u = c • wholes u') ∧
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
      (∀ s p : DataRun n, ∀ x ∈ X0, ∀ E ∈ E0, readZ ((wholes ((s.andThen u).andThen p)) *ᵥ x) E = readZ ((wholes ((s.andThen u').andThen p)) *ᵥ x) E) →
      ∀ a b s p : DataRun n, ∀ x ∈ X0, ∀ E ∈ E0,
        readZ ((wholes ((s.andThen ((a.andThen u).andThen b)).andThen p)) *ᵥ x) E = readZ ((wholes ((s.andThen ((a.andThen u').andThen b)).andThen p)) *ᵥ x) E) ∧
    -- clause 5, any two-ended scores
    (∀ (X0 Y0 : Set (Fin n → GaussianInt)) (u u' : DataRun n),
      (∀ s p : DataRun n, ∀ x ∈ X0, ∀ y ∈ Y0, scoreZ x y (wholes ((s.andThen u).andThen p)) = scoreZ x y (wholes ((s.andThen u').andThen p))) →
      ∀ a b s p : DataRun n, ∀ x ∈ X0, ∀ y ∈ Y0,
        scoreZ x y (wholes ((s.andThen ((a.andThen u).andThen b)).andThen p)) = scoreZ x y (wholes ((s.andThen ((a.andThen u').andThen b)).andThen p))) ∧
    -- what the completed experiments give back
    (∀ u u' : DataRun n, (∀ (s p : DataRun n) (x : Fin n → GaussianInt) E, readZ ((wholes ((s.andThen u).andThen p)) *ᵥ x) E = readZ ((wholes ((s.andThen u').andThen p)) *ᵥ x) E) ↔
      ∀ x E, readZ (wholes u *ᵥ x) E = readZ (wholes u' *ᵥ x) E) ∧
    (∀ u u' : DataRun n, (∀ (s p : DataRun n) (x y : Fin n → GaussianInt), scoreZ x y (wholes ((s.andThen u).andThen p)) = scoreZ x y (wholes ((s.andThen u').andThen p))) ↔ wholes u = wholes u') ∧
    -- the null ideal
    (∀ X : Matrix (Fin n) (Fin n) GaussianInt,
      X ∈ Submodule.span ℤ {D | ∃ u u' : DataRun n, (∀ x E, readZ (wholes u *ᵥ x) E = readZ (wholes u' *ᵥ x) E) ∧ D = wholes u - wholes u'} ↔
        ∃ Y ∈ Submodule.span ℤ (Set.range (wholes (n := n))), X = (⟨1, -1⟩ : GaussianInt) • Y) := by
  have w : (wholes : DataRun n → _) = DataRun.matZ := funext wholes_eq
  simp only [w]; exact end_09_K2_on_numbers hn

theorem sides_number (P : Fam n) (r : Fin n) : ((gaussN (sides P) r : GaussianInt) : ℂ) = -(1 + Complex.I) * number P r := by
  induction P with
  | nil => simp [sides, count, number, famNum, gaussN, gaussOf, GaussianInt.toComplex_def]
  | cons x P ih =>
    have b : number (x :: P) r = phases (data x) r + number P r := by simp [number, famNum]
    have c : gaussN (sides (x :: P)) r = ⟨if data x (r, false) = true then 1 else -1, if data x (r, true) = true then 1 else -1⟩ + gaussN (sides P) r := by
      ext <;> simp [sides, count, gaussN, gaussOf]
    rw [b, c, map_add, ih, mul_add]; congr 1
    simp only [phases]
    cases data x (r, false) <;> cases data x (r, true) <;> simp [ph, GaussianInt.toComplex_def] <;> ring_nf <;> simp <;> ring

/-- **10. K2 read on the raw form's two sides.** What a run does to them is what is counted after it. -/
theorem r10_K2_read_on_S (hn : 0 < n) :
    (∀ x : ℤ × ℤ, gaussOf (APFOccupant.StripForm.round x) = ⟨0, 1⟩ * gaussOf x) ∧
    (∀ (u : DataRun n) (P : Fam n), sides (after [u] P) = onSides u (sides P)) ∧
    (∀ (P : Fam n) (r : Fin n), sides (after [knock n] P) r = APFOccupant.StripForm.round (sides P r)) ∧
    Function.Bijective (gaussN (n := n)) ∧
    (∀ u u' : DataRun n, (∀ x E, readS (onSides u x) E = readS (onSides u' x) E) ↔ ∃ c : GaussianInt, star c * c = 1 ∧ wholes u = c • wholes u') ∧
    (∀ E : Matrix (Fin n) (Fin n) GaussianInt, Eᴴ = E → (∀ x, readS x E = readS x 1) → E = 1) ∧
    (∀ A : Matrix (Fin n) (Fin n) GaussianInt, (A.map GaussianInt.toComplex).PosSemidef ↔ Aᴴ = A ∧ ∀ x, 0 ≤ readS x A) := by
  obtain ⟨a, b, c, d, e, f⟩ := end_10_K2_read_on_S hn
  have on : ∀ (u : DataRun n) x, gaussN (onSides u x) = wholes u *ᵥ gaussN x := fun u x => by funext r; ext <;> rfl
  have run : ∀ (u : DataRun n) (P : Fam n), sides (after [u] P) = onSides u (sides P) := fun u P => c.1 (by
    rw [on]; funext r
    apply GaussianInt.toComplex_injective
    rw [sides_number, number_after_one, wholes_eq]
    have t : ∀ v : Fin n → GaussianInt, GaussianInt.toComplex ((u.matZ *ᵥ v) r) = (u.mat *ᵥ fun i => GaussianInt.toComplex (v i)) r := fun v => by
      simp only [mulVec, dotProduct, map_sum, map_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [show ((u.matZ r i : GaussianInt) : ℂ) = u.mat r i from congrFun (congrFun (ractZ_map u.word) r) i]
    rw [t, show (fun i => GaussianInt.toComplex (gaussN (sides P) i)) = (-(1 + Complex.I)) • number P from funext fun i => sides_number P i, mulVec_smul]; rfl)
  have sr : ∀ (u : DataRun n) x, sRun u.word x = onSides u x := fun u x => c.1 (by rw [b, on, wholes_eq])
  refine ⟨a, run, fun P r => ?_, c, fun u u' => by simpa only [sr, wholes_eq] using d u u', e, f⟩
  have h : gaussN (sides (after [knock n] P)) r = gaussOf (APFOccupant.StripForm.round (sides P r)) := by
    rw [run, on, a, wholes_eq]
    apply GaussianInt.toComplex_injective
    have m : (knock n).matZ = (⟨0, 1⟩ : GaussianInt) • 1 := by
      ext1 i j
      apply GaussianInt.toComplex_injective
      rw [show (((knock n).matZ i j : GaussianInt) : ℂ) = (knock n).mat i j from congrFun (congrFun (ractZ_map (knock n).word) i) j, all_once_is_the_common_knock.1]
      by_cases k : i = j <;> simp [k, GaussianInt.toComplex_def]
    rw [m, smul_mulVec, one_mulVec]; rfl
  have g : Function.Injective gaussOf := fun x y h => by
    have h1 := congrArg Zsqrtd.re h; have h2 := congrArg Zsqrtd.im h
    exact Prod.ext h1 h2
  exact g h

open APFSib.K1OnTallies in
/-- **11. K1 on tallies.** The class a run prepares from ring `r` is its column there, and the completed score of one run with another is read at ring `r`. -/
theorem r11_K1_on_tallies (r : Fin n) :
    IsBilinear (scoreT (n := n)) ∧ IsNondegenerate (scoreT (n := n)) ∧ FaithfulNonnegDiagonal (scoreT (n := n)) (LinearEquiv.refl ℝ (Fin n → ℂ)) ∧
    Linearizes (fun v w : DataRun n => (readZ (Pi.single r 1) ((wholes v)ᴴ * wholes w) : ℝ)) (fun v i => does v i r) (fun w i => does w i r) (scoreT (n := n)) ∧
    Submodule.span ℝ (Set.range fun (w : DataRun n) i => does w i r) = ⊤ ∧
    (∀ e p : Fin n → ℂ, acrossKnockT e p = - acrossKnockT p e) ∧
    (∀ e p : Fin n → ℂ, star e ⬝ᵥ p = (scoreT e p : ℂ) - Complex.I * acrossKnockT e p) ∧
    (∀ x y : Fin n → GaussianInt, scoreT (fun i => GaussianInt.toComplex (y i)) (fun i => GaussianInt.toComplex (x i)) = (scoreZ x y 1 : ℝ)) := by
  obtain ⟨a, b, c, d, e, f, g, h⟩ := end_11_K1_on_tallies r
  have cl : ∀ w : DataRun n, classT r w.word = fun i => does w i r := fun w => by
    funext i
    show GaussianInt.toComplex ((ractZ w.word *ᵥ Pi.single r 1) i) = _
    rw [does_eq, show w.mat i r = ((ractZ w.word i r : GaussianInt) : ℂ) from (congrFun (congrFun (ractZ_map w.word) i) r).symm]; simp
  have sc : ∀ v w : DataRun n, wordScoreZ r v.word w.word = readZ (Pi.single r 1) ((wholes v)ᴴ * wholes w) := fun v w => by
    rw [wordScoreZ, wholes_eq, wholes_eq, ← the_adjoint_of_a_runs_map_is_its_walk_back]; rfl
  exact ⟨a, b, c, by simpa only [cl, sc] using d, by simpa only [cl] using e, f, g, h⟩

theorem act_by (N L : ℕ) (E : Ev n) : actBy N L E = act N L E := (act_eq N L E).symm

theorem share_by {T : Outs n → DataRun n} (hT : MarksAll T) (L : ℕ) (P : Fam n) (S : List (DataRun n)) : shareBy eps T L (P.map data) S = shareOne eps T L P S := (shareOne_eq hT L P S).symm

open APFBuilder.Derived658 APFSib.Place in
/-- **12. The older K5 end, on two data rings.** The turn onto the next axis, what keeps the part on one side, the common knock and the three questions are runs of crossings. -/
theorem r12_the_older_K5_on_two_data_rings (he : 0 < eps) (T : Outs 2 → DataRun 2) (hT : MarksAll T) :
    ∃ (relay : List (DataRun 2)) (side : Bool → List (DataRun 2)) (axis : Fin 3 → DataRun 2), relay.length = 2 ∧ (∀ s, (side s).length = 2) ∧
    (num relay = relayM ∧ (∀ s, num (side s) = (2 : ℂ) • sideM s) ∧ does (knock 2) = Complex.I • 1) ∧
    (∀ (S : List (DataRun 2)) (P : Fam 2), ray ((after S P).map data) = num S * ray (P.map data) * (num S)ᴴ) ∧
    ((∀ Z, (act 2 1 [relay] Z).trace = Z.trace) ∧ (∀ Z, (act 1 2 [side true, side false] Z).trace = Z.trace) ∧ (∀ Z, act 1 1 [[knock 2]] Z = Z) ∧
      ∀ (N L : ℕ) (E : Ev 2), CompletelyPositive (act N L E)) ∧
    ((∀ k, does (axis k) = axisM k) ∧
      (relayMᴴ * axisM 0 * relayM = (2 : ℂ) • axisM 1 ∧ relayMᴴ * axisM 1 * relayM = (2 : ℂ) • axisM 2 ∧ relayMᴴ * axisM 2 * relayM = (2 : ℂ) • axisM 0) ∧
      ∀ j k, j ≠ k → axisM j * axisM k = -(axisM k * axisM j)) ∧
    (∀ (P P' : Fam 2) (c : ℝ), 0 < c → ray (P'.map data) = (c : ℂ) • ray (P.map data) → ∀ L (S : List (DataRun 2)), shareOne eps T L P' S = shareOne eps T L P S) ∧
    ∀ P P' : Fam 2, number P ≠ 0 → number P' ≠ 0 →
      ((∀ k, shareOne eps T 1 P [axis k] = shareOne eps T 1 P' [axis k]) ↔ ∀ L (S : List (DataRun 2)), shareOne eps T L P S = shareOne eps T L P' S) := by
  obtain ⟨relay, side, axis, l1, l2, ⟨m1, m2, m3⟩, b, ⟨c1, c2, c3, c4⟩, ⟨d1, d2, d3⟩, f, g⟩ := end_12_the_older_K5_on_two_data_rings eps he T hT
  have nm : ∀ S : List (DataRun 2), (S.map DataRun.mat).sum = num S := fun S => by rw [num]; congr 1; exact List.map_congr_left fun u _ => (does_eq u).symm
  refine ⟨relay, side, axis, l1, l2, ⟨by rw [← nm]; exact m1, fun s => by rw [← nm]; exact m2 s, by rw [does_eq]; exact m3⟩, fun S P => ?_,
    ⟨by simpa only [act_by] using c1, by simpa only [act_by] using c2, by simpa only [act_by] using c3, by simpa only [act_by] using c4⟩, ⟨by simpa only [does_eq] using d1, d2, d3⟩,
    fun P P' c hc h L S => ?_, fun P P' hP hP' => ?_⟩
  · rw [data_after, ← nm]; exact b S _
  · have := f _ _ c hc h L S; rwa [share_by hT, share_by hT] at this
  · have := g (asPrep P hP) (asPrep P' hP'); simp only [asPrep, share_by hT] at this; exact this

theorem runs_generate (n : ℕ) (hn : 0 < n) : Algebra.adjoin ℝ (Set.range (does (n := n))) = ⊤ := by
  rw [show (does : DataRun n → _) = DataRun.mat from funext does_eq, (end_13_the_far_end hn).1, the_ring_words_generate_every_complex_map]

theorem toOld_is (x : RunEf n) : (toOld x).1 = x.1 := by rw [toOld]

theorem toNew (hn : 0 < n) (x : APFSib.TheFarEndAtTheEnds.OccEf n) : ∃ y : RunEf n, y.1 = x.1 := ⟨⟨x.1, by rw [runs_generate n hn]; exact Algebra.mem_top, x.2.2⟩, rfl⟩

theorem does_unitary (u : DataRun n) : (does u)ᴴ * does u = 1 := by rw [does_eq]; exact ract_unitary u.word

end APFSib.Lines
