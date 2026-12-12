/-
APF Foundation Ledger — theorem candidate, 2026-12-10
name: APFSeeker_the_ring_interiors_can_be_cleared_with_both_feedback_forms_kept
title: A native zero-charge preparation at the actual occupant
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The actual occupant, the original marks step, and the ledger of place sides.
status: Constructed preparation on the supplied original context.
statement: A single chosen wire executes at the actual occupant, keeps every grid entry and both feedbacks, gives blank ring interiors and keeps zero addresses.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed
 or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheWireThatKeepsTheTwoFeedbackCells

set_option autoImplicit false

namespace Seeker.Ring109

open APFPaper1.Continuation APFOne APFMark.Inside
open LawsOfForm (value)

/-- Both held sides are invariant under the wire at every raw state. -/
theorem retainedSides (m : APFMark.Words.St twoModulators) (i : Fin 2) :
    sideAt twoModulators.dims twoModulators.content i
      (runWire twoModulators.dims retainFeedbackWire m) =
    sideAt twoModulators.dims twoModulators.content i m := by
  fin_cases i <;> rfl

/-- The whole grid stays in place and the wire executes unconditionally. -/
theorem retainedRun (z : APFOne.St gTwo) :
    Executes step retainFeedback z (z.1,runWire twoModulators.dims retainFeedbackWire z.2) :=
  ⟨_,⟨trivial,rfl⟩,rfl⟩

/-- A place whose side is fixed on every raw state has no entry in this fragment's ledger. -/
theorem retainedKeys : resource gTwo ⟨gTwo,retainFeedback⟩ = ∅ := by
  classical
  have hw : APFMark.Words.keptFrag twoModulators twoModulators twoModulators
      (.wire twoModulators retainFeedbackWire) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨_,_,_,z,hz⟩ := Finset.mem_filter.mp hi
    exact hz (retainedSides z i)
  change (APFMark.Words.keptFrag twoModulators twoModulators twoModulators
    (.wire twoModulators retainFeedbackWire)).map (inrE gTwo) ∪ ∅ = ∅
  rw [hw]
  simp

/-- The four preserved cells keep their raw forms. Each ring's other eight cells read blank. -/
theorem retainedReadings (m : APFMark.Words.St twoModulators) :
    let z := runWire twoModulators.dims retainFeedbackWire m
    z.1 = m.1 ∧ z.2 0 = m.2 0 ∧ z.2 9 = m.2 9 ∧
    readsCell (firstOf z) = (value (m.2 0), fun _ => false) ∧
    readsCell (secondOf z) = (value (m.2 9), fun _ => false) := by
  dsimp only
  refine ⟨?_,rfl,rfl,Prod.ext rfl ?_,Prod.ext rfl ?_⟩
  · funext i
    fin_cases i <;> rfl
  · funext j
    fin_cases j <;> rfl
  · funext j
    fin_cases j <;> rfl

/-- The same zero-charge move is available from the literal original occupant, regardless of
the ring bits hidden by its choice of representative. -/
theorem occupantCanReach (C : NNReal) (p : APFPaper6.TurnRule3.V3) :
    let x := occTwo p
    Executes step retainFeedback x (x.1,runWire twoModulators.dims retainFeedbackWire x.2) ∧
    InClass C gTwo x ⟨gTwo,retainFeedback⟩ := by
  intro x
  refine ⟨retainedRun x,⟨_,retainedRun x⟩,?_⟩
  rw [retainedKeys]
  simp [APFOne.calibration]

/-- On the literal occupant the fragment also preserves every member of the original
carried task, including the grid record and the two place sides. -/
theorem occupantRetainsTask (C : NNReal) (hr : Respects C) (p : APFPaper6.TurnRule3.V3) :
    let x := occTwo p
    let y : APFOne.St gTwo := (x.1,runWire twoModulators.dims retainFeedbackWire x.2)
    ∀ t ∈ (alignTwo C hr p).carried, t.val (APFB01.physicalClass (InClass C gTwo) y) = true := by
  intro x y t ht
  have origin := (alignTwo C hr p).active t ht
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
  change d.val x = true at origin
  change d.val y = true
  rcases Finset.mem_insert.mp hd with h | h
  · subst d
    exact origin
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact (retainedSides x.2 i).trans origin

end Seeker.Ring109
