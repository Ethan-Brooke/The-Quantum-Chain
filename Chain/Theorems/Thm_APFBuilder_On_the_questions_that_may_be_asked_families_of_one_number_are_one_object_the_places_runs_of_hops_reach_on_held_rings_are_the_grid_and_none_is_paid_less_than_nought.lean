/-
name: APFBuilder_On_the_questions_that_may_be_asked_families_of_one_number_are_one_object_the_places_runs_of_hops_reach_on_held_rings_are_the_grid_and_none_is_paid_less_than_nought
title: On the questions that may be asked families of one number are one object, the places runs of hops reach on held rings are the grid, and none is paid less than nought
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, call 7's three ends on the questions that may be asked (Closet builder/662), 23 December 2026, after Auditor 309. Research, carried under record 196. Definitions are placed apart from theorems.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. each_may_be_asked, what_is_paid_is_no_less_than_nought, they_are_enough.
 2. one_drawing_one_object, one_number_one_object.
 3. one_place_exactly_when_one_count, the_places_are_the_grid.
note: The object is what can follow a family on this fragment of held rings. That the places of the physical grid are such is not shown. Which runs of hops can be made is supposed in two ways. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_AQuestionThatMayBeAskedAndWhatCanFollowAFamilyOfReadingsAndThePlaceARunOfHopsReachesOnSuchQuestions
import Theorems.Thm_APFBuilder_With_an_object_what_can_follow_it_objects_no_record_tells_apart_are_one_families_of_one_number_are_one_and_the_places_runs_of_hops_reach_on_held_rings_are_the_grid
import Definitions.Def_APFBuilder_WhatCanFollowAFamilyOfReadingsAndARecordOfItAndTheMarksThatARunOfHopsLeavesOnHeldRingsAndThePlaceItReaches

set_option autoImplicit false

namespace APFBuilder.Derived662

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K5OnTheOccupant

open APFOriented APFOccupant.AnyRings APFSib.NoRepeats APFBuilder.Derived661

open scoped ComplexOrder

variable {n : ℕ}

/-- **1. Each of them is an effect, between nought and one.** -/
theorem each_may_be_asked (x : MayBeAsked n) : (effectAt x.1.2.1 x.1.2.2).PosSemidef ∧ (1 - effectAt x.1.2.1 x.1.2.2).PosSemidef :=
  effectAt_of_few x.1.2.1 x.1.2.2 x.2.2 x.2.1

/-- **2. And what it is paid is no less than nought.** -/
theorem what_is_paid_is_no_less_than_nought (e : ℝ) (he : 0 ≤ e) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o) (P : List (Outs n)) (x : MayBeAsked n) :
    0 ≤ follows e T P x := by
  obtain ⟨⟨R, L, S⟩, hL, hS⟩ := x
  have l0 : (0 : ℝ) < L := by exact_mod_cast hL
  have pos := (effectAt_of_few L S hS hL).1.dotProduct_mulVec_nonneg (famNum (endsAfter R P))
  have back : ∀ (x : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ), twoEnded x x Mᴴ = twoEnded x x M := fun x M => by
    simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dotProduct_mulVec, ← star_mulVec, Matrix.star_dotProduct]
    exact Complex.conj_re _
  have eq : twoEnded (famNum (endsAfter R P)) (famNum (endsAfter R P)) (effectAt L S) =
      1 / (2 * L) * (L * twoEnded (famNum (endsAfter R P)) (famNum (endsAfter R P)) 1 +
        twoEnded (famNum (endsAfter R P)) (famNum (endsAfter R P)) (APFSib.K2OnTheOccupant.runNum S)) := by
    rw [effectAt, map_add, map_smul, map_smul, map_add, back, smul_eq_mul, smul_eq_mul]; field_simp; ring
  have g : 0 ≤ twoEnded (famNum (endsAfter R P)) (famNum (endsAfter R P)) (effectAt L S) := (Complex.nonneg_iff.1 pos).1
  rw [eq] at g
  simp only [follows, whatFollows]
  rw [paidAt_eq e T hT]
  exact mul_nonneg he (by have := (mul_nonneg_iff_of_pos_left (by positivity : (0 : ℝ) < 1 / (2 * L))).1 g; exact this)

/-- **3. They give the same object as all of them.** Two references one apart recover the rest (Auditor 309). -/
theorem they_are_enough (e : ℝ) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o) (P Q : List (Outs n)) :
    follows e T P = follows e T Q ↔ whatFollows e T P = whatFollows e T Q := by
  refine ⟨fun h => ?_, fun h => by funext x; rw [follows, follows, h]⟩
  funext x
  obtain ⟨R, L, S⟩ := x
  have a := congrFun h ⟨(R, S.length + 1, S), by simp⟩
  have b := congrFun h ⟨(R, S.length + 2, S), by simp⟩
  simp only [follows, whatFollows, paidAt_eq e T hT, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at a b ⊢
  linear_combination ((S.length : ℝ) + 2 - L) * a + ((L : ℝ) - S.length - 1) * b

/-- **4. One drawing, one object.** -/
theorem one_drawing_one_object (e : ℝ) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o) (F F' : SetFamily n) (h : setDrawing F = setDrawing F') :
    objectOf e T F = objectOf e T F' :=
  (they_are_enough e T hT _ _).2 (families_of_one_drawing_are_one_on_held_rings e T hT F F' h)

/-- **5. One number, one object;** and one object has one number, up to a phase over all of it: every reading of the one is the other's. -/
theorem one_number_one_object (e : ℝ) (he : 0 < e) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o) (F F' : SetFamily n) :
    (numN (setDrawing F) = numN (setDrawing F') → objectOf e T F = objectOf e T F') ∧
    (objectOf e T F = objectOf e T F' → ∀ A : Matrix (Fin n) (Fin n) GaussianInt, Aᴴ = A →
      twoEnded (famNum (together F)) (famNum (together F)) (A.map GaussianInt.toComplex) =
        twoEnded (famNum (together F')) (famNum (together F')) (A.map GaussianInt.toComplex)) :=
  ⟨fun h => (they_are_enough e T hT _ _).2 ((families_of_one_number_are_one_on_held_rings e he T hT F F').1 h),
    fun h => (families_of_one_number_are_one_on_held_rings e he T hT F F').2 ((they_are_enough e T hT _ _).1 h)⟩

variable {d : ℕ}

/-- **6. One place exactly when one count along every axis.** -/
theorem one_place_exactly_when_one_count (e : ℝ) (he : 0 < e) (T : Outs (d + 1) → List (Hold (d + 1))) (hT : ∀ o, Tests (T o) o) (w w' : List (Fin d × Bool)) :
    placeOf e T w = placeOf e T w' ↔ steps w = steps w' :=
  (they_are_enough e T hT _ _).trans (APFBuilder.Derived661.one_place_exactly_when_one_count e he T hT w w')

/-- **7. The places are the grid.** The places that the runs which can be made reach sit one to one in the grid: the start at nought, a hop one step along its
axis. What is supposed is of which runs can be made: that the empty one can, and that a run that can be made can be made less its last hop. It is said of the
marks that a run leaves on held rings, a ring for each axis and one that no hop touches. -/
theorem the_places_are_the_grid (e : ℝ) (he : 0 < e) (T : Outs (d + 1) → List (Hold (d + 1))) (hT : ∀ o, Tests (T o) o)
    (Made : List (Fin d × Bool) → Prop) (hM0 : Made []) (hMt : ∀ h w, Made (h :: w) → Made w) :
    (∀ h w, placeOf e T (h :: w) = hopOn e T h (placeOf e T w)) ∧
    ∃ E : {p : MayBeAsked (d + 1) → ℝ // ∃ w, Made w ∧ placeOf e T w = p} → (Fin d → ℤ), Function.Injective E ∧
      E ⟨placeOf e T [], [], hM0, rfl⟩ = 0 ∧
      (∀ w (hw : Made w), E ⟨placeOf e T w, w, hw, rfl⟩ = steps w) ∧
      (∀ (h : Fin d × Bool) w (hw : Made (h :: w)),
        E ⟨placeOf e T (h :: w), h :: w, hw, rfl⟩ =
          (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + E ⟨placeOf e T w, w, hMt h w hw, rfl⟩) ∧
      ∀ v, (∃ p, E p = v) ↔ ∃ w, Made w ∧ steps w = v := by
  classical
  have one := one_place_exactly_when_one_count (d := d) e he T hT
  refine ⟨fun h w => ?_, ?_⟩
  · have q : ∃ v, placeOf e T v = placeOf e T w := ⟨w, rfl⟩
    rw [hopOn, dif_pos q, one, steps, steps, (one _ _).1 q.choose_spec]
  · have E : ∀ w (p : {p : MayBeAsked (d + 1) → ℝ // ∃ w, Made w ∧ placeOf e T w = p}), placeOf e T w = p.1 → steps p.2.choose = steps w := fun w p h =>
      (one _ _).1 (p.2.choose_spec.2.trans h.symm)
    refine ⟨fun p => steps p.2.choose, fun p q h => ?_, E [] _ rfl, fun w _ => E w _ rfl, fun h w hw => ?_, fun v => ⟨?_, ?_⟩⟩
    · exact Subtype.ext (p.2.choose_spec.2.symm.trans (((one _ _).2 h).trans q.2.choose_spec.2))
    · show steps _ = _ + steps _
      rw [E (h :: w) _ rfl, E w _ rfl, steps]
    · rintro ⟨p, rfl⟩; exact ⟨p.2.choose, p.2.choose_spec.1, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨⟨placeOf e T w, w, hw, rfl⟩, E w _ rfl⟩

end APFBuilder.Derived662
