import FixedStart
import Definitions.Def_APFOne_TheActualUseOfTheOneWorld

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6.TurnRule3
open APFOne.ServingMotion APFOne.ServingMotion.FixedStart

namespace APFOne.InstalledUse

/-- Keep pass 223's exact support assignment on the full carried family of the actual word. -/
theorem full_joint_with_actual_use (C : NNReal) (hr : Respects C) (p0 : V3) :
    pKeepTwo p0 ∈ APFB06.extensionalJoint (maint gTwo)
      (fun p s t => suff gTwo p s (APFB06.taskEquiv (InClass C gTwo) (Delta gTwo) (hr gTwo) t))
      (fun p t s => usesActual gTwo p (APFB06.taskEquiv (InClass C gTwo) (Delta gTwo) (hr gTwo) t) s)
      (alignTwo C hr p0).carried := by
  intro t ht
  obtain ⟨s, hs, ⟨r, hrs, hread⟩, _⟩ := in_full_joint C hr p0 t ht
  exact ⟨supportOf gTwo (pKeepTwo p0) _, fun _ hx => hx.1,
    ⟨r, ⟨hs hrs, hread⟩, hread⟩, rfl⟩

/-- On each carried task some kept record actually figures in the assigned support. Deleting
    that record from the proposed support makes its use for that task false. -/
theorem removing_used_record_fails_for_every_part (C : NNReal) (hr : Respects C) (p0 : V3) :
    ∀ t ∈ (alignTwo C hr p0).carried,
      let d := APFB06.taskEquiv (InClass C gTwo) (Delta gTwo) (hr gTwo) t
      let p := pKeepTwo p0
      ∃ r ∈ supportOf gTwo p d,
        usesActual gTwo p d (supportOf gTwo p d) ∧
          ¬ usesActual gTwo p d ((supportOf gTwo p d) \ {r}) := by
  intro t ht
  dsimp only
  obtain ⟨s, _, ⟨r, hrin, _⟩, heq⟩ := full_joint_with_actual_use C hr p0 t ht
  replace heq : s = supportOf gTwo (pKeepTwo p0) _ := heq
  rw [heq] at hrin
  refine ⟨r, hrin, rfl, ?_⟩
  intro h
  have hr' := hrin
  rw [← (show _ = supportOf gTwo (pKeepTwo p0) _ from h)] at hr'
  exact hr'.2 (Set.mem_singleton _)

/-- Vary just the original, already drawn opposed-pair record. -/
noncomputable def clearPair (p0 : V3) (x : St gTwo) : St gTwo :=
  ((Function.update x.1.1 (APFPaper6.TiedGrid.pairRec (0, 0) p0 false) false, x.1.2), x.2)

theorem clearing_only_the_pair_blocks_the_same_word (C : NNReal) (p0 : V3) (x : St gTwo) :
    (clearPair p0 x).1.2 = x.1.2 ∧ (clearPair p0 x).2 = x.2 ∧
    (∀ k, k ≠ APFPaper6.TiedGrid.pairRec (0, 0) p0 false → (clearPair p0 x).1.1 k = x.1.1 k) ∧
    ¬ InClass C gTwo (clearPair p0 x) (pKeepTwo p0).val := by
  refine ⟨rfl, rfl, fun k hk => Function.update_of_ne hk _ _, ?_⟩
  rintro ⟨⟨y, he⟩, _⟩
  have h := ((executes_iff _ _ _).1 he).1
  simp only [clearPair, Function.update_self, Bool.false_eq_true] at h

private def readPair (p0 : V3) : Fr gTwo gTwo :=
  .grid _ (APFPaper6.TiedGrid.rdFr (0, 0) (.inr (p0, false)))

private def drawBoth : Fr gTwo gTwo :=
  .marks _ (.wire _ (APFMark.Inside.prWire _ (APFMark.Inside.marksAt APFMark.Inside.twoModulators Finset.univ)))

/-- These are all the fragment boundaries of this two-fragment word. The first fragment reads
    the already present pair record without altering even the raw state. The second preserves
    the entire continuation profile on this preparation. -/
theorem every_fragment_boundary_is_stationary (C : NNReal) (p0 : V3) :
    (pKeepTwo p0).val.2 = Word.cons (readPair p0) (Word.single drawBoth) ∧
    ∀ m y : St gTwo, step _ _ (readPair p0) (drawnStart p0) m → step _ _ drawBoth m y →
      m = drawnStart p0 ∧ InClass C gTwo m = InClass C gTwo y := by
  refine ⟨rfl, ?_⟩
  intro m y hread hdraw
  have hm : m = drawnStart p0 := hread.2
  subst m
  have he : Executes step (pKeepTwo p0).val.2 (drawnStart p0) y :=
    ⟨_, hread, _, hdraw, rfl⟩
  exact ⟨rfl, (unchanged_profile_iff_both_cells_drawn C p0 _ _ he).2 (fun _ => rfl)⟩

/-- The stationary preparation retains the actual alignment, all three carried tasks, the same
    protocol and the whole bill. Its admission genuinely depends on one of the paid records. -/
theorem stationary_run_using_the_pair (C : NNReal) (hC : 1 ≤ C) (hr : Respects C) (p0 : V3) :
    let x := drawnStart p0
    let p := pKeepTwo p0
    (⟨gTwo, alignTwo C hr p0⟩ ∈ actualJointTwo C hr p0) ∧
    (p ∈ APFB06.extensionalJoint (maint gTwo)
      (fun q s t => suff gTwo q s (APFB06.taskEquiv (InClass C gTwo) (Delta gTwo) (hr gTwo) t))
      (fun q t s => usesActual gTwo q (APFB06.taskEquiv (InClass C gTwo) (Delta gTwo) (hr gTwo) t) s)
      (alignTwo C hr p0).carried) ∧
    InClass C gTwo x p.val ∧ Executes step p.val.2 x (finish x) ∧
    calibration gTwo (resource gTwo p.val) = 3 ∧ InClass C gTwo x = InClass C gTwo (finish x) ∧
    ¬ InClass C gTwo (clearPair p0 x) p.val := by
  dsimp only
  obtain ⟨ha, he, hp, hf⟩ := stationary_three_record_run C hC p0
  exact ⟨Set.mem_singleton _, full_joint_with_actual_use C hr p0, ha, he, hp, hf,
    (clearing_only_the_pair_blocks_the_same_word C p0 _).2.2.2⟩

#print axioms full_joint_with_actual_use
#print axioms removing_used_record_fails_for_every_part
#print axioms clearing_only_the_pair_blocks_the_same_word
#print axioms every_fragment_boundary_is_stationary
#print axioms stationary_run_using_the_pair
end APFOne.InstalledUse
