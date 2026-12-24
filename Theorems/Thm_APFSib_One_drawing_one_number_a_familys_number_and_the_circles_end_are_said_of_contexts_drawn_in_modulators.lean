/-
name: APFSib_One_drawing_one_number_a_familys_number_and_the_circles_end_are_said_of_contexts_drawn_in_modulators
title: One drawing, one number, a family's number and the circle's end, said of contexts drawn in modulators
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 2026-12-23, on the author's "You take 8" (22:00) and record 278 (22:58). After Sib's trial of 22:14 (MSG 687) and Auditor 318 and 319. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. a_familys_number_is_its_members_sum_on_marks.
 2. one_drawing_one_form_on_marks: families with one drawing are one form for every question that may be asked.
 3. one_number_one_form_on_marks: so are families of one number; and families of one form have every reading of the one number alike.
 4. the_circles_end_on_marks: the runs a link's modulators give multiply the number of what crosses by the link's number, and the turns so made fill the circle to any fineness.
note: The scope, in the words the author approved (record 278, Auditor 318): "We work in a fragment built from Spencer-Brown's eight-mark modulators. At each occupied width we put
 the data rings beside a reference ring, start them settled and let each settle again after crossing its input. We read gates 3 and 7 against the reference. We use the holds of
 record 193 and the admission and price conditions of B06. This describes the example we use. We make no claim that every context or link has this form."
 For rows 5608 and 5401, and the end on a family's number, said of the modulators. Families are finite sets of contexts, no member repeated.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_ContextsAndFamiliesDrawnInModulatorsTheirDrawingTheirNumberAndALinkAsTheSettledModulatorsItCarries

set_option autoImplicit false

namespace APFSib.OnMarks

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout APFSib.K1FromTheTable

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFSib.K1Finish APFSib.HeldRingWorld APFBuilder.OccupantRebuilt Matrix

open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K5OnTheOccupant APFMark.Inside APFBuilder.FamiliesAsForms APFBuilder.Derived658

variable {n : ℕ}

/-- **1.** -/
theorem a_familys_number_is_its_members_sum_on_marks (F : Finset (DrawnCtx n)) (r : Fin n) : numberOf F r = ∑ x ∈ F, signsOf (x r) := by
  have e : ∀ x : DrawnCtx n, signsOf (x r) = ∑ ab : Bool × Bool, if outR (x r) false = ab.1 ∧ outR (x r) true = ab.2 then (⟨signZ ab.1, signZ ab.2⟩ : GaussianInt) else 0 := fun x => by
    rw [Finset.sum_eq_single (outR (x r) false, outR (x r) true)]
    · simp [signsOf]
    · rintro ⟨a, b⟩ _ h
      rw [if_neg]; rintro ⟨h1, h2⟩; exact h (Prod.ext h1.symm h2.symm)
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ab _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rfl

theorem the_number_is_the_vector (F : Finset (DrawnCtx n)) (r : Fin n) : (1 + Complex.I) * famNum (sideBySide F) r = ((numberOf F r : GaussianInt) : ℂ) := by
  have one : ∀ z : MarkRing, (1 + Complex.I) * ph (outR z false) (outR z true) = ((signsOf z : GaussianInt) : ℂ) := fun z => by
    cases h : outR z false <;> cases h' : outR z true <;> simp [signsOf, h, h', ph, signZ, GaussianInt.toComplex_def] <;> ring_nf <;> simp <;> ring
  have l : ∀ L : List (Outs n), (L.map phases).sum r = (L.map fun o => phases o r).sum := fun L => by
    induction L with
    | nil => rfl
    | cons o L ih => simp [ih]
  rw [a_familys_number_is_its_members_sum_on_marks, map_sum, famNum, l, sideBySide, List.map_map, Finset.sum_map_toList, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => one (x r)

theorem of_one_number_one_vector (F F' : Finset (DrawnCtx n)) (h : numberOf F = numberOf F') : famNum (sideBySide F) = famNum (sideBySide F') := by
  funext r
  have ne : (1 + Complex.I) ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
  exact mul_left_cancel₀ ne (by rw [the_number_is_the_vector, the_number_is_the_vector, h])

/-- **3.** -/
theorem one_number_one_form_on_marks (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o) (F F' : Finset (DrawnCtx n)) :
    (numberOf F = numberOf F' → APFBuilder.FamiliesAsForms.OneForm T (sideBySide F) (sideBySide F')) ∧
    (APFBuilder.FamiliesAsForms.OneForm T (sideBySide F) (sideBySide F') → ∀ A : Matrix (Fin n) (Fin n) GaussianInt, Aᴴ = A →
      twoEnded (famNum (sideBySide F)) (famNum (sideBySide F)) (A.map GaussianInt.toComplex) =
        twoEnded (famNum (sideBySide F')) (famNum (sideBySide F')) (A.map GaussianInt.toComplex)) :=
  ⟨fun h => APFBuilder.AddedUp.families_of_one_number_are_one_form T hT _ _ (of_one_number_one_vector F F' h), fun h A hA => APFBuilder.AddedUp.one_form_has_one_reading T hT _ _ h A hA⟩

/-- **2.** -/
theorem one_drawing_one_form_on_marks (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o) (F F' : Finset (DrawnCtx n)) (h : drawingOf F = drawingOf F') :
    APFBuilder.FamiliesAsForms.OneForm T (sideBySide F) (sideBySide F') :=
  (one_number_one_form_on_marks T hT F F').1 (by funext r; simp only [numberOf, h])

theorem the_runs_of_one_ring (z : MarkRing) :
    APFSib.K2OnTheOccupant.runNum (runsOfRing z) = ((signsOf z : GaussianInt) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  have i3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  simp only [APFSib.K2OnTheOccupant.runNum, runsOfRing, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, APFBuilder.Derived658.ract_knocks, ← add_smul]
  congr 1
  cases h : outR z false <;> cases h' : outR z true <;> simp [signsOf, h, h', signZ, GaussianInt.toComplex_def', i3]

theorem the_runs_across (l : List MarkRing) :
    APFSib.K2OnTheOccupant.runNum (runsAcross l) = (((l.map signsOf).sum : GaussianInt) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  induction l with
  | nil => simp [runsAcross, APFSib.K2OnTheOccupant.runNum]
  | cons z l ih =>
    rw [show runsAcross (z :: l) = runsOfRing z ++ runsAcross l from rfl, runNum_append, ih, the_runs_of_one_ring, List.map_cons, List.sum_cons, ← add_smul, GaussianInt.toComplex_add]

open APFOccupant.Crossings in
/-- **4.** -/
theorem the_circles_end_on_marks :
    (∀ (l : List MarkRing) (P : List (Outs 1)), famNum (endsAfter (runsAcross l) P) = ((crossingOf l 1 : GaussianInt) : ℂ) • famNum P) ∧
    ∀ σ : GaussianInt →+* GaussianInt, DenseRange (fun w : List (List MarkRing × Bool) => turnOf (APFOccupant.Crossings.runNum crossingOf σ w)) := by
  refine ⟨fun l P => by rw [endsAfter_num, the_runs_across, Matrix.smul_mulVec, Matrix.one_mulVec]; simp [crossingOf], fun σ => ?_⟩
  -- a link that carries two settled modulators of one kind and one of another has the number 1 + 3i, which never comes back
  obtain ⟨a, a0, a1⟩ := every_two_outputs_are_met false false
  obtain ⟨b, b0, b1⟩ := every_two_outputs_are_met true false
  have num : ([a, a, b].map signsOf).sum = (⟨1, 3⟩ : GaussianInt) := by simp only [signsOf, a0, a1, b0, b1, List.map_cons, List.map_nil]; decide
  have inf : ∀ k : ℕ, 0 < k → (⟨1, 3⟩ : GaussianInt) ^ k ≠ star (⟨1, 3⟩ : GaussianInt) ^ k := fun k hk e => by
    have := (APFOccupant.RawTally.comes_back_exactly_on_the_axes_and_diagonals (⟨1, 3⟩ : GaussianInt)).1 ⟨k, hk, e⟩
    revert this; decide
  have run : ∀ k, APFOccupant.Crossings.runNum crossingOf σ (List.replicate k ([a, a, b], true)) = (⟨1, 3⟩ : GaussianInt) ^ k := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, show APFOccupant.Crossings.runNum crossingOf σ (([a, a, b], true) :: List.replicate k ([a, a, b], true)) =
        hopMap crossingOf σ ([a, a, b], true) (APFOccupant.Crossings.runNum crossingOf σ (List.replicate k ([a, a, b], true))) from rfl, ih, pow_succ]
      simp only [hopMap, if_true, crossingOf, AddMonoidHom.coe_mulLeft, num]
      rw [mul_comm]
  refine Dense.mono ?_ (APFSib.TheKnockRespected.the_turns_of_the_powers_are_dense _ inf)
  rintro _ ⟨k, rfl⟩
  exact ⟨List.replicate k ([a, a, b], true), by simp only [run]⟩

end APFSib.OnMarks
