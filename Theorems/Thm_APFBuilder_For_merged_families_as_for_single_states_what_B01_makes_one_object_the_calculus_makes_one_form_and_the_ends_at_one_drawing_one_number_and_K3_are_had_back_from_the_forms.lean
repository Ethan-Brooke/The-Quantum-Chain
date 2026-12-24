/-
name: APFBuilder_For_merged_families_as_for_single_states_what_B01_makes_one_object_the_calculus_makes_one_form_and_the_ends_at_one_drawing_one_number_and_K3_are_had_back_from_the_forms
title: For merged families as for single states what B01 makes one object the calculus makes one form, and the ends at one drawing, one number and K3 are had back from the forms
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, B01 for merged families, for K1 and for K3 (Closet builder/667), 23 December 2026. Research, carried under record 196. Definitions are placed apart from theorems.
status: PROVED (standard axioms or fewer).
statement: in words.
 one_object_exactly_when_one_form, one_drawing_again, one_number_again, one_place_again, one_form_one_object, K3_again.
note: B01 stays installed, and in the count until the Auditor and the author say otherwise. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFBuilder_With_each_mark_by_a_side_of_its_own_and_sides_unnamed_two_families_are_one_form_exactly_when_all_questions_are_paid_alike_so_one_drawing_one_number_and_the_grid_follow
import Theorems.Thm_APFBuilder_K3_with_the_circle_exact_holds_with_its_same_object_said_in_forms_a_run_walked_back_and_all_rings_knocked_once_being_one_form_with_the_start_by_the_algebra_of_the_mark
import Definitions.Def_APFBuilder_ARowWithEachThingBesideASideOfItsOwnWhenItIsItsOwnReverseAndTwoFamiliesAsOneForm

set_option autoImplicit false

namespace APFBuilder.FormsAndObjects

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2FixedClose

open APFOriented APFOccupant.AnyRings APFSib.NoRepeats APFBuilder.Derived661 APFBuilder.Derived662 APFBuilder.AnyRule APFBuilder.StatesAsForms LawsOfForm

open APFBuilder.FamiliesAsForms (OneForm one_form_exactly_when_every_question_is_paid_alike)

variable {n : ℕ}

/-- **1. For merged families too, B01's object is the calculus's own equality,** the sides having no names: two families have one object, which is what every later question
that may be asked is paid, exactly when they are one form. -/
theorem one_object_exactly_when_one_form (e : ℝ) (he : e ≠ 0) (T : Outs n → List (Hold n)) (P P' : List (Outs n)) :
    follows e T P = follows e T P' ↔ OneForm T P P' :=
  ⟨fun h => (one_form_exactly_when_every_question_is_paid_alike e he T P P').2 fun x => congrFun h x,
    fun h => funext fun x => (one_form_exactly_when_every_question_is_paid_alike e he T P P').1 h x⟩

/-- 2. the end at one drawing, as it stands on the tree -/
theorem one_drawing_again (e : ℝ) (he : e ≠ 0) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o) (F F' : SetFamily n) (h : setDrawing F = setDrawing F') :
    type_of% (Derived662.one_drawing_one_object e T hT F F' h) :=
  (one_object_exactly_when_one_form e he T _ _).2 (FamiliesAsForms.one_drawing_one_form T hT F F' h)

/-- 3. the end at one number, as it stands on the tree -/
theorem one_number_again (e : ℝ) (he : 0 < e) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o) (F F' : SetFamily n) :
    type_of% (Derived662.one_number_one_object e he T hT F F') :=
  ⟨fun h => (one_object_exactly_when_one_form e he.ne' T _ _).2 ((FamiliesAsForms.one_number_one_form T hT F F').1 h),
    fun h => (FamiliesAsForms.one_number_one_form T hT F F').2 ((one_object_exactly_when_one_form e he.ne' T _ _).1 h)⟩

/-- 4. the places of the two ends are the same places -/
theorem one_place_again {d : ℕ} (e : ℝ) (he : e ≠ 0) (T : Outs (d + 1) → List (Hold (d + 1))) (w w' : List (Fin d × Bool)) :
    Derived662.placeOf e T w = Derived662.placeOf e T w' ↔ FamiliesAsForms.placeOf T w = FamiliesAsForms.placeOf T w' := by
  rw [FamiliesAsForms.placeOf, FamiliesAsForms.placeOf, (FamiliesAsForms.one_form_is_an_equivalence T).quot_mk_eq_iff]
  exact one_object_exactly_when_one_form e he T _ _

variable [ru : AfterARecord]

/-- what is one form is one object -/
theorem one_form_one_object (m : Made) (e : NNReal) (C : ℕ → NNReal) (x y : StM m n) (hx : x.2 = ∅) (hy : y.2 = ∅)
    (h : Algebra (formOf (m.outs n x.1)) (formOf (m.outs n y.1))) : APFB01.physicalClass (CtAny m e C n) x = APFB01.physicalClass (CtAny m e C n) y := by
  refine AnyRule.what_reads_alike_is_one_object m e C x y hx hy (funext fun o => ?_)
  have key : ∀ z : Outs (n + 1), eval (taking {o}) (formOf z) = readAgainst z o := fun z => by
    rw [Bool.eq_iff_iff, the_form_reads]
    refine ⟨fun h => h o (by simp [taking]), fun h p hp => ?_⟩
    have : p = o := by simpa [taking, eq_comm, each_has_its_own_side.eq_iff] using hp
    rw [this]; exact h
  rw [← key, ← key]; exact LawsOfForm.Proof.sound h _

/-- 5. K3's end, as it stands -/
theorem K3_again (m : Made) (e : NNReal) (C : ℕ → NNReal) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o) (he : 0 < e) (hn : 2 ≤ n) :
    type_of% (K3_for_any_rule m e C T hT he hn) := by
  obtain ⟨⟨⟨a1, a2, a3⟩, b, c, d, f, g, i, j, k, l, p, ⟨q1, q2⟩⟩, r, s, t, u, v⟩ := K3InForms.K3_in_forms m e T hT he hn
  refine ⟨⟨⟨a1, fun w x hx l hl => ?_, a3⟩, b, c, d, f, g, i, j, k, l, p, ⟨q1, fun k x y hx hy h => one_form_one_object m e C y x hy hx (q2 k x y hx hy h)⟩⟩, r, s, t, fun L S h => ?_, v⟩
  · obtain ⟨y, h1, h2, h3, h4⟩ := a2 w x hx l hl
    exact ⟨y, h1, h2, h3, one_form_one_object m e C y x h2 hx h4⟩
  · obtain ⟨W, w1, w2, w3⟩ := u L S h
    refine ⟨W, w1, w2, fun x hx l hl => ?_⟩
    obtain ⟨y, h1, h2, h3, h4⟩ := w3 x hx l hl
    exact ⟨y, h1, h2, h3, one_form_one_object m e C y x h2 hx h4⟩

end APFBuilder.FormsAndObjects
