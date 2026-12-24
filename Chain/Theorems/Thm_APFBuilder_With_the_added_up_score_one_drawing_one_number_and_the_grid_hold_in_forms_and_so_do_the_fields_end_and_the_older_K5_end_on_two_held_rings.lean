/-
name: APFBuilder_With_the_added_up_score_one_drawing_one_number_and_the_grid_hold_in_forms_and_so_do_the_fields_end_and_the_older_K5_end_on_two_held_rings
title: With the added up score one drawing one number and the grid hold in forms and so do the fields end and the older K5 end on two held rings
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Results of Sib and the builder already on the tree, said again with a family scored by its members own scores added up (record 276, Auditor 316; after Sibs trial of 23 December and builder/673), 23 December 2026. No landed file is changed. Definitions are placed apart from theorems.
status: PROVED (standard axioms or fewer).
statement: in words.
 the_fields_end_on_held_rings, told_by_its_ray, one_run_asked, three_questions_settle_it, the_older_K5_end_on_two_held_rings, its_own_reverse_exactly_when_paid_alike, one_form_exactly_when_every_question_is_paid_alike, one_form_is_an_equivalence, families_of_one_number_are_one_form, one_form_has_one_reading, one_drawing_one_form, one_number_one_form, one_place_exactly_when_one_count, the_places_are_the_grid.
note: A familys score is its members own scores added up (record 276, a disclosed reading on the fixed fragment). It is the older score, number for number. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFBuilder_With_the_added_up_score_a_question_is_a_states_reading_of_its_effect_one_members_question_is_answered_as_if_alone_and_loops_are_told_by_completed_scores
import Definitions.Def_APFBuilder_AFamilysScoreAsItsMembersOwnScoresAddedUpAndWhatTheEndsSayBuiltOnIt
import Theorems.Thm_APFBuilder_On_held_rings_the_ends_of_the_circle_and_the_field_and_the_older_K5_end_hold_with_no_premise_on_links_or_places_or_axes_and_three_questions_settle_what_two_rings_hold
import Theorems.Thm_APFBuilder_With_each_mark_by_a_side_of_its_own_and_sides_unnamed_two_families_are_one_form_exactly_when_all_questions_are_paid_alike_so_one_drawing_one_number_and_the_grid_follow

set_option autoImplicit false

section

namespace APFBuilder.AddedUp

open APFBuilder.Derived658

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K3OnTheOccupant APFSib.K5OnTheOccupant

open APFOriented APFOccupant.AnyRings

open APFPaper5.K1.SideAndRing APFOccupant.Crossings

variable {n : ℕ}

/-- **4. The field's end, for whatever family of contexts there is at each point.** One knock of all of it turns its number by a quarter, at every point at once,
and no question at any point sees it. Nothing is supposed of what a place is, so nothing of record 107 is used. -/
theorem the_fields_end_on_held_rings (e : ℝ) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o) {Pt : Type*} (F : Pt → List (Outs n)) :
    (∀ p, famNum ((F p).map cknock) = Complex.I • famNum (F p)) ∧
    ∀ p L (S : List (List (RMove n))), shareAt e T L ((F p).map cknock) S = shareAt e T L (F p) S := by
  refine ⟨fun p => famNum_knocked (F p), fun p L S => ?_⟩
  have same : ∀ A : List (List (RMove n)), paidAt e T L ((F p).map cknock) A = paidAt e T L (F p) A := fun A => by
    rw [paidAt_eq e T hT, paidAt_eq e T hT, famNum_knocked]
    have t : ∀ (x : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ), twoEnded (Complex.I • x) (Complex.I • x) M = twoEnded x x M := fun x M => by
      simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul]
      simp
    rw [t, t]
  rw [shareAt, shareAt, same, same]

open APFSib.Place

/-- **9. A family is told by its ray, and any one number over all of it is not seen.** Two families whose rays are one up to a positive size answer every
question alike. This was record 218's reading, and call 37's scale. -/
theorem told_by_its_ray (e : ℝ) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o) (P P' : List (Outs n)) (c : ℝ) (hc : 0 < c)
    (h : ray P' = (c : ℂ) • ray P) (L : ℕ) (S : List (List (RMove n))) : shareAt e T L P' S = shareAt e T L P S := by
  have pay : ∀ A : List (List (RMove n)), paidAt e T L P' A = c * paidAt e T L P A := fun A => by
    rw [paidAt_eq e T hT, paidAt_eq e T hT]
    have t : ∀ M : Matrix (Fin n) (Fin n) ℂ, twoEnded (famNum P') (famNum P') M = c * twoEnded (famNum P) (famNum P) M := fun M => by
      rw [by_the_ray, by_the_ray, h, Matrix.mul_smul, Matrix.trace_smul]; simp
    rw [t, t]; ring
  rw [shareAt, shareAt, pay, pay, mul_div_mul_left _ _ hc.ne']

/-- what the question of one run, asked against one run that does nothing, returns -/
theorem one_run_asked (e : ℝ) (he : 0 < e) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o) (P : Prep n) (w : List (RMove n)) :
    shareAt e T 1 P.1 [w] = 1 / 2 + twoEnded (famNum P.1) (famNum P.1) (ract w) / (2 * twoEnded (famNum P.1) (famNum P.1) 1) := by
  have hs := size_pos P
  rw [shareAt, paidAt_eq e T hT, paidAt_eq e T hT, reference_num, show APFSib.K2OnTheOccupant.runNum [w] = ract w by simp [APFSib.K2OnTheOccupant.runNum]]
  simp only [Nat.cast_one, one_smul, one_mul]
  field_simp
  ring

/-- **10. And nothing more than the three.** Two families on two rings answer every question alike as soon as they answer the three alike, the one along each
axis. So what a way with two headings holds is one two-part number, read along each of three axes, up to a phase and a size. This was the ruling of 19
November, 13:31. -/
theorem three_questions_settle_it (e : ℝ) (he : 0 < e) (T : Outs 2 → List (Hold 2)) (hT : ∀ o, Tests (T o) o) (P P' : Prep 2) :
    (∀ k, shareAt e T 1 P.1 [axisRun k] = shareAt e T 1 P'.1 [axisRun k]) ↔ ∀ L (S : List (List (RMove 2))), shareAt e T L P.1 S = shareAt e T L P'.1 S := by
  refine ⟨fun h L S => (told_by_its_ray e T hT P.1 P'.1 (twoEnded (famNum P'.1) (famNum P'.1) 1 / twoEnded (famNum P.1) (famNum P.1) 1)
    (div_pos (size_pos P') (size_pos P)) ?_ L S).symm, fun h k => h 1 _⟩
  have s := size_pos P
  have s' := size_pos P'
  have t : ∀ k, twoEnded (famNum P'.1) (famNum P'.1) (axisM k) =
      twoEnded (famNum P'.1) (famNum P'.1) 1 / twoEnded (famNum P.1) (famNum P.1) 1 * twoEnded (famNum P.1) (famNum P.1) (axisM k) := fun k => by
    have q := h k
    rw [one_run_asked e he T hT, one_run_asked e he T hT, axis_is_one_run] at q
    field_simp at q ⊢
    linarith
  have c : (twoEnded (famNum P.1) (famNum P.1) 1 : ℂ) ≠ 0 := by exact_mod_cast s.ne'
  rw [ray, ray, from_the_three (famNum P'.1), from_the_three (famNum P.1), t 0, t 1, t 2]
  push_cast
  simp only [smul_add, smul_smul]
  congr 1
  · congr 1
    · congr 1
      · congr 1; field_simp
      · congr 1; ring
    · congr 1; ring
  · congr 1; ring

/-- **12. The older K5 end, on two held rings.** Its clauses for these maps are the new K5's, for every event. What it took from the grid is said here of a member of
two rings: how its number goes under the turn, that the turn goes round three axes and is then back, that its ray alone tells it and a size over all of it is not
seen, and that three questions settle it. -/
theorem the_older_K5_end_on_two_held_rings (e : ℝ) (he : 0 < e) (T : Outs 2 → List (Hold 2)) (hT : ∀ o, Tests (T o) o) :
    -- the moves are the occupant's own runs, merged
    (APFSib.K2OnTheOccupant.runNum relayRuns = relayM ∧ (∀ s, APFSib.K2OnTheOccupant.runNum (sideRuns s) = (2 : ℂ) • sideM s) ∧
      APFSib.K2OnTheOccupant.runNum bothKnocked = Complex.I • 1) ∧
    -- what they do to what a family holds, by its rank-one matrix
    (∀ (S : Branch 2) (P : List (Outs 2)), ray (endsAfter S P) = APFSib.K2OnTheOccupant.runNum S * ray P * (APFSib.K2OnTheOccupant.runNum S)ᴴ) ∧
    -- as events they keep every trace, and every event is positive beside every reference
    ((∀ Z, (actOf 2 1 [relayRuns] Z).trace = Z.trace) ∧ (∀ Z, (actOf 1 2 [sideRuns true, sideRuns false] Z).trace = Z.trace) ∧
      (∀ Z, actOf 1 1 [bothKnocked] Z = Z) ∧ ∀ (N L : ℕ) (E : Event 2), CompletelyPositive (actOf N L E)) ∧
    -- three axes, and then back
    ((∀ k, ract (axisRun k) = axisM k) ∧
      (relayMᴴ * axisM 0 * relayM = (2 : ℂ) • axisM 1 ∧ relayMᴴ * axisM 1 * relayM = (2 : ℂ) • axisM 2 ∧ relayMᴴ * axisM 2 * relayM = (2 : ℂ) • axisM 0) ∧
      ∀ j k, j ≠ k → axisM j * axisM k = -(axisM k * axisM j)) ∧
    -- a family is told by its ray, up to a size
    (∀ (P P' : List (Outs 2)) (c : ℝ), 0 < c → ray P' = (c : ℂ) • ray P → ∀ L S, shareAt e T L P' S = shareAt e T L P S) ∧
    -- and nothing more than its readings along the three
    ∀ P P' : Prep 2, (∀ k, shareAt e T 1 P.1 [axisRun k] = shareAt e T 1 P'.1 [axisRun k]) ↔
      ∀ L (S : List (List (RMove 2))), shareAt e T L P.1 S = shareAt e T L P'.1 S :=
  ⟨⟨the_relay_is_two_runs, a_side_is_two_runs, the_common_knock_is_one_run⟩, ray_after,
    ⟨the_moves_are_events.1.2, the_moves_are_events.2.1.2, the_moves_are_events.2.2.1, fun N L E => (the_moves_are_events.2.2.2 N L E).2⟩,
    ⟨axis_is_one_run, the_turn_goes_round_the_axes, the_axes_are_unlike⟩, fun P P' c hc h L S => told_by_its_ray e T hT P P' c hc h L S,
    fun P P' => three_questions_settle_it e he T hT P P'⟩

end APFBuilder.AddedUp

end

section

namespace APFBuilder.AddedUp

open APFBuilder.FamiliesAsForms

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K5OnTheOccupant

open APFOriented APFOccupant.AnyRings APFSib.NoRepeats APFBuilder.Derived661 APFBuilder.Derived662 APFBuilder.StatesAsForms LawsOfForm

variable {n : ℕ}

/-- **2. The one with the other turned over is its own reverse exactly when the two are paid alike.** What is paid is half of `e` for each mark left once each mark drawn
beside its reverse is gone. The left side has no number in it. -/
theorem its_own_reverse_exactly_when_paid_alike (e : ℝ) (he : e ≠ 0) (A B : List (Outs n)) :
    ItsOwnReverse (oneWithTheOtherTurnedOver A B) ↔ membersBills e A = membersBills e B := by
  have shut : ∀ f ∈ oneWithTheOtherTurnedOver A B, Shut f := fun f hf => by
    rcases List.mem_append.1 hf with h | h
    · exact laid_out_is_shut A f h
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 h; exact (shut_crossed (laid_out_is_shut B g hg)).1
  have s := the_senses_add (oneWithTheOtherTurnedOver A B)
  have t : ((oneWithTheOtherTurnedOver A B).map sense).sum = ∑ i, oriented A i - ∑ i, oriented B i := by
    rw [oneWithTheOtherTurnedOver, List.map_append, List.sum_append, the_senses_of_a_family, List.map_map]
    have : ∀ l : List Expr, (l.map (sense ∘ Expr.cross)).sum = -(l.map sense).sum := fun l => by
      induction l with
      | nil => rfl
      | cons f l ih =>
        have v : valueOf (.cross f) = !valueOf f := rfl
        simp only [List.map_cons, List.sum_cons, ih, Function.comp, sense, v]
        cases valueOf f <;> simp <;> ring
    rw [this, the_senses_of_a_family]; ring
  rw [t] at s
  have f : ∀ L : List (Outs n), membersBills e L = e / 2 * ((∑ i, oriented L i : ℤ) : ℝ) := fun L => by
    have one : ∀ o : Outs n, ∑ i : Rd n, (if o i then (1 : ℤ) else -1) = 2 * ((APFSib.K1Experiments.marked o).card : ℤ) - 2 * n := fun o => by
      have h1 : ∀ i : Rd n, (if o i then (1 : ℤ) else -1) = 2 * (if o i = true then 1 else 0) - 1 := fun i => by cases o i <;> rfl
      rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
      simp [APFSib.K1Experiments.marked, Fintype.card_prod, mul_comm]
    induction L with
    | nil => simp [membersBills, oriented]
    | cons o L ih =>
      have a : membersBills e (o :: L) = (e * ((APFSib.K1Experiments.marked o).card : ℝ) - e * (2 * n) / 2) + membersBills e L := by simp [membersBills]
      have b : (∑ i, oriented (o :: L) i : ℤ) = (2 * ((APFSib.K1Experiments.marked o).card : ℤ) - 2 * n) + ∑ i, oriented L i := by
        rw [← one, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by simp [oriented]
      rw [a, b, ih]; push_cast; ring
  rw [its_own_reverse_exactly_when _ shut, f, f, mul_right_inj' (div_ne_zero he two_ne_zero), Int.cast_inj]
  constructor <;> intro h <;> omega

/-- so two families are one form exactly when every question that may be asked is paid alike -/
theorem one_form_exactly_when_every_question_is_paid_alike (e : ℝ) (he : e ≠ 0) (T : Outs n → List (Hold n)) (P P' : List (Outs n)) :
    OneForm T P P' ↔ ∀ x : MayBeAsked n, paidAt e T x.1.2.1 (endsAfter x.1.1 P) x.1.2.2 = paidAt e T x.1.2.1 (endsAfter x.1.1 P') x.1.2.2 :=
  forall_congr' fun _ => its_own_reverse_exactly_when_paid_alike e he _ _

theorem one_form_is_an_equivalence (T : Outs n → List (Hold n)) : Equivalence (OneForm T) := by
  have h := one_form_exactly_when_every_question_is_paid_alike (1 : ℝ) one_ne_zero T
  exact ⟨fun P => (h P P).2 fun _ => rfl, fun a => (h _ _).2 fun x => ((h _ _).1 a x).symm, fun a b => (h _ _).2 fun x => ((h _ _).1 a x).trans ((h _ _).1 b x)⟩

theorem families_of_one_number_are_one_form (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o) (P P' : List (Outs n)) (h : famNum P = famNum P') : OneForm T P P' :=
  (one_form_exactly_when_every_question_is_paid_alike 1 one_ne_zero T P P').2 fun x => by
    rw [paidAt_eq 1 T hT, paidAt_eq 1 T hT, endsAfter_num, endsAfter_num, h]

theorem one_form_has_one_reading (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o) (P P' : List (Outs n)) (h : OneForm T P P')
    (A : Matrix (Fin n) (Fin n) GaussianInt) (hA : Aᴴ = A) :
    twoEnded (famNum P) (famNum P) (A.map GaussianInt.toComplex) = twoEnded (famNum P') (famNum P') (A.map GaussianInt.toComplex) := by
  have h' := (one_form_exactly_when_every_question_is_paid_alike 1 one_ne_zero T P P').1 h
  have one : APFSib.K2OnTheOccupant.runNum ([[]] : Branch n) = 1 := by simp [APFSib.K2OnTheOccupant.runNum, ract]
  have read : ∀ S, twoEnded (famNum P) (famNum P) (APFSib.K2OnTheOccupant.runNum S) = twoEnded (famNum P') (famNum P') (APFSib.K2OnTheOccupant.runNum S) := fun S => by
    have a := h' ⟨([[]], S.length + 1, S), by simp⟩
    have b := h' ⟨([[]], S.length + 2, S), by simp⟩
    simp only [paidAt_eq 1 T hT, endsAfter_num, one, Matrix.one_mulVec, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, one_mul] at a b
    linear_combination ((S.length : ℝ) + 2) * a - ((S.length : ℝ) + 1) * b
  obtain ⟨L, S, hL, -, hS⟩ := which_effects_are_asked.2.2 A hA
  have back : ∀ (x : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ), twoEnded x x Mᴴ = twoEnded x x M := fun x M => by
    simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dotProduct_mulVec, ← star_mulVec, Matrix.star_dotProduct]
    exact Complex.conj_re _
  have l0 : (L : ℝ) ≠ 0 := by positivity
  have eq : A.map GaussianInt.toComplex = (1 / 4 : ℝ) • (APFSib.K2OnTheOccupant.runNum S + (APFSib.K2OnTheOccupant.runNum S)ᴴ) := by
    rw [effectAt, add_right_inj] at hS
    have q := congrArg (fun M => (L : ℝ) • M) hS
    simp only [smul_smul] at q
    rw [show (L : ℝ) * (1 / L) = 1 by field_simp, show (L : ℝ) * (1 / (4 * L)) = 1 / 4 by field_simp, one_smul] at q
    exact q.symm
  rw [eq, map_smul, map_smul, map_add, map_add, back, back, read S]

/-- **3. One drawing, one form.** -/
theorem one_drawing_one_form (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o) (F F' : SetFamily n) (h : setDrawing F = setDrawing F') :
    OneForm T (together F) (together F') :=
  families_of_one_number_are_one_form T hT _ _ (one_number_there F F' (by rw [h]))

/-- **4. One number, one form;** and one form has one number, up to a phase over all of it: every reading of the one is the other's. -/
theorem one_number_one_form (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o) (F F' : SetFamily n) :
    (numN (setDrawing F) = numN (setDrawing F') → OneForm T (together F) (together F')) ∧
    (OneForm T (together F) (together F') → ∀ A : Matrix (Fin n) (Fin n) GaussianInt, Aᴴ = A →
      twoEnded (famNum (together F)) (famNum (together F)) (A.map GaussianInt.toComplex) =
        twoEnded (famNum (together F')) (famNum (together F')) (A.map GaussianInt.toComplex)) :=
  ⟨fun h => families_of_one_number_are_one_form T hT _ _ (one_number_there F F' h), fun h A hA => one_form_has_one_reading T hT _ _ h A hA⟩

variable {d : ℕ}

/-- **5. One place exactly when one count along every axis.** -/
theorem one_place_exactly_when_one_count (T : Outs (d + 1) → List (Hold (d + 1))) (hT : ∀ o, Tests (T o) o) (w w' : List (Fin d × Bool)) :
    APFBuilder.FamiliesAsForms.placeOf T w = APFBuilder.FamiliesAsForms.placeOf T w' ↔ steps w = steps w' := by
  rw [APFBuilder.FamiliesAsForms.placeOf, APFBuilder.FamiliesAsForms.placeOf, (one_form_is_an_equivalence T).quot_mk_eq_iff]
  constructor
  · intro h
    funext j
    have q := one_form_has_one_reading T hT _ _ h (Matrix.single 0 j.succ 1 + Matrix.single j.succ 0 1)
      (by rw [conjTranspose_add, conjTranspose_single, conjTranspose_single, star_one]; exact add_comm _ _)
    have r : ∀ v : List (Fin d × Bool), twoEnded (famNum (marksOf v)) (famNum (marksOf v))
        ((Matrix.single 0 j.succ 1 + Matrix.single j.succ 0 1 : Matrix (Fin (d + 1)) (Fin (d + 1)) GaussianInt).map GaussianInt.toComplex) = 8 * (steps v j : ℝ) := fun v => by
      rw [Matrix.map_add _ (map_add _), twoEnded, LinearMap.coe_mk, AddHom.coe_mk, add_mulVec, dotProduct_add]
      have one : ∀ a b : Fin (d + 1), star (famNum (marksOf v)) ⬝ᵥ ((Matrix.single a b (1 : GaussianInt)).map GaussianInt.toComplex *ᵥ famNum (marksOf v)) =
          star (famNum (marksOf v) a) * famNum (marksOf v) b := fun a b => by
        rw [show (Matrix.single a b (1 : GaussianInt)).map GaussianInt.toComplex = Matrix.single a b 1 by
          ext i k; simp only [Matrix.map_apply, Matrix.single_apply]; split_ifs <;> simp]
        simp [Matrix.single_mulVec, dotProduct, Function.update_apply, mul_ite]
      rw [one, one, (number_of_a_run v).1, (number_of_a_run v).2 j]
      simp; ring
    rw [r, r] at q
    exact_mod_cast (mul_left_cancel₀ (by norm_num) q : (steps w j : ℝ) = steps w' j)
  · intro h
    refine families_of_one_number_are_one_form T hT _ _ (funext fun k => ?_)
    refine Fin.cases ?_ (fun j => ?_) k
    · rw [(number_of_a_run w).1, (number_of_a_run w').1]
    · rw [(number_of_a_run w).2 j, (number_of_a_run w').2 j, h]

/-- **6. The places are the grid.** The places that the runs which can be made reach sit one to one in the grid: the start at nought, a hop one step along its axis. What is
supposed is of which runs can be made: that the empty one can, and that a run that can be made can be made less its last hop. It is said of the marks that a run leaves
on held rings, a ring for each axis and one that no hop touches. -/
theorem the_places_are_the_grid (T : Outs (d + 1) → List (Hold (d + 1))) (hT : ∀ o, Tests (T o) o)
    (Made : List (Fin d × Bool) → Prop) (hM0 : Made []) (hMt : ∀ h w, Made (h :: w) → Made w) :
    (∀ h w w', APFBuilder.FamiliesAsForms.placeOf T w = APFBuilder.FamiliesAsForms.placeOf T w' → APFBuilder.FamiliesAsForms.placeOf T (h :: w) = APFBuilder.FamiliesAsForms.placeOf T (h :: w')) ∧
    ∃ E : {p : Quot (OneForm T) // ∃ w, Made w ∧ APFBuilder.FamiliesAsForms.placeOf T w = p} → (Fin d → ℤ), Function.Injective E ∧
      E ⟨APFBuilder.FamiliesAsForms.placeOf T [], [], hM0, rfl⟩ = 0 ∧
      (∀ w (hw : Made w), E ⟨APFBuilder.FamiliesAsForms.placeOf T w, w, hw, rfl⟩ = steps w) ∧
      (∀ (h : Fin d × Bool) w (hw : Made (h :: w)),
        E ⟨APFBuilder.FamiliesAsForms.placeOf T (h :: w), h :: w, hw, rfl⟩ =
          (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + E ⟨APFBuilder.FamiliesAsForms.placeOf T w, w, hMt h w hw, rfl⟩) ∧
      ∀ v, (∃ p, E p = v) ↔ ∃ w, Made w ∧ steps w = v := by
  classical
  have one := one_place_exactly_when_one_count (d := d) T hT
  refine ⟨fun h w w' q => by rw [one, steps, steps, (one _ _).1 q], ?_⟩
  have E : ∀ w (p : {p : Quot (OneForm T) // ∃ w, Made w ∧ APFBuilder.FamiliesAsForms.placeOf T w = p}), APFBuilder.FamiliesAsForms.placeOf T w = p.1 → steps p.2.choose = steps w := fun w p h =>
    (one _ _).1 (p.2.choose_spec.2.trans h.symm)
  refine ⟨fun p => steps p.2.choose, fun p q h => ?_, E [] _ rfl, fun w _ => E w _ rfl, fun h w hw => ?_, fun v => ⟨?_, ?_⟩⟩
  · exact Subtype.ext (p.2.choose_spec.2.symm.trans (((one _ _).2 h).trans q.2.choose_spec.2))
  · show steps _ = _ + steps _
    rw [E (h :: w) _ rfl, E w _ rfl, steps]
  · rintro ⟨p, rfl⟩; exact ⟨p.2.choose, p.2.choose_spec.1, rfl⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨⟨APFBuilder.FamiliesAsForms.placeOf T w, w, hw, rfl⟩, E w _ rfl⟩

end APFBuilder.AddedUp

end
