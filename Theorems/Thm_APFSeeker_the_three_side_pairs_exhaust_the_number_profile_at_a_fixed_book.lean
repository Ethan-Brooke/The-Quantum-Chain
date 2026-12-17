/-
APF Foundation Ledger — private research, Seeker 221
name: APFSeeker_the_three_side_pairs_exhaust_the_number_profile_at_a_fixed_book
title: The first three side pairs exhaust the continuation profile at fixed book, even at fixed weight
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 v2.31 and Supplement v7.33, row 2275 and MarkWorld, Builder 484.
statement: The first three side pairs exhaust the continuation profile at fixed book, even at fixed weight. Relative sign can be invisible.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_only_matrix_meeting_the_relayed_readings_is_the_outer_product

set_option autoImplicit false

namespace Seeker.Read221

open APFTwoG APFTwoG.KFiveReading APFTwoG.MarkWorld APFPaper1.Continuation

theorem back (u : NumG) : relay (relay (relay u)) = gmul 2 2 u := by
  ext <;> simp only [relay,gmul] <;> ring

theorem tailRuns {g h k : Fin 3} (f : Fr g h) (w : Word Fr h k) (x : St) :
    (∃ z, Executes step (.cons f w) x z) ↔
      runs f x ∧ ∃ z, Executes step w (act f x) z := by
  constructor
  · rintro ⟨z,y,⟨hf,rfl⟩,hz⟩
    exact ⟨hf,z,hz⟩
  · rintro ⟨hf,z,hz⟩
    exact ⟨z,act f x,⟨hf,rfl⟩,hz⟩

/-- After the first successful make, the number is a nonzero Gaussian
multiple of the same axis, regardless of the incoming relative sign. -/
theorem axisRuns {g h : Fin 3} (w : Word Fr g h) (rec : Rc → Bool)
    (s : Bool) (u : NumG) (hu : SideOpen s u) :
    (∃ z, Executes step w (rec,partOn s u) z) ↔
      ∃ z, Executes step w (rec,if s then ⟨1,0,0,0⟩ else ⟨0,0,1,0⟩) z := by
  cases s
  · have e : partOn false u = gmul u.y u.z ⟨0,0,1,0⟩ := by
      ext <;> simp [partOn,gmul]
    rw [e]
    exact a_word_runs_from_a_multiple_exactly_when_it_runs u.y u.z hu w (rec,⟨0,0,1,0⟩)
  · have e : partOn true u = gmul u.r u.x ⟨1,0,0,0⟩ := by
      ext <;> simp [partOn,gmul]
    rw [e]
    exact a_word_runs_from_a_multiple_exactly_when_it_runs u.r u.x hu w (rec,⟨1,0,0,0⟩)

theorem threeSuffice {g h : Fin 3} (w : Word Fr g h)
    (rec : Rc → Bool) (u v : NumG)
    (a : ∀ s, SideOpen s u ↔ SideOpen s v)
    (b : ∀ s, SideOpen s (relay u) ↔ SideOpen s (relay v))
    (c : ∀ s, SideOpen s (relay (relay u)) ↔ SideOpen s (relay (relay v))) :
    (∃ z, Executes step w (rec,u) z) ↔ ∃ z, Executes step w (rec,v) z := by
  induction w generalizing rec u v with
  | nil => exact ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩⟩
  | cons f w ih =>
    rw [tailRuns, tailRuns]
    cases f with
    | rd s => exact and_congr Iff.rfl (ih rec u v a b c)
    | cross =>
      refine and_congr Iff.rfl (ih rec (relay u) (relay v) b c ?_)
      intro s
      rw [back, back, a_side_is_open_after_a_nonzero_multiple_exactly_when_before 2 2
        (Or.inl two_ne_zero) s u, a_side_is_open_after_a_nonzero_multiple_exactly_when_before
        2 2 (Or.inl two_ne_zero) s v]
      exact a s
    | mk s =>
      have ax (r : Rc → Bool) (hu : SideOpen s u) (hv : SideOpen s v) :=
        (axisRuns w r s u hu).trans (axisRuns w r s v hv).symm
      simp only [runs,act,made]
      constructor
      · rintro ⟨hu,hw⟩
        have hv := (a s).mp hu
        exact ⟨hv,(ax _ hu hv).mp hw⟩
      · rintro ⟨hv,hw⟩
        have hu := (a s).mpr hv
        exact ⟨hu,(ax _ hu hv).mpr hw⟩

/-- The native resource is literally a subset of the six addresses. -/
theorem paid (g : Fin 3) (x : St) (w : WordFrom Fr g) :
    InClass g x w ↔ ∃ z, Executes step w.2 x z := by
  refine ⟨And.left, fun h => ⟨h,?_⟩⟩
  have h' : (resource g w).card ≤ 6 := by
    simpa [Rc] using Finset.card_le_univ (resource g w)
  change ((resource g w).card : NNReal) ≤ 6
  exact_mod_cast h'

theorem threeIff (g : Fin 3) (rec : Rc → Bool) (u v : NumG) :
    InClass g (rec,u) = InClass g (rec,v) ↔
      (∀ s, SideOpen s u ↔ SideOpen s v) ∧
      (∀ s, SideOpen s (relay u) ↔ SideOpen s (relay v)) ∧
      (∀ s, SideOpen s (relay (relay u)) ↔ SideOpen s (relay (relay v))) := by
  constructor
  · intro h
    have eq {k : Fin 3} (w : Word Fr g k) :
        (∃ z, Executes step w (rec,u) z) ↔ ∃ z, Executes step w (rec,v) z :=
      (paid g (rec,u) ⟨k,w⟩).symm.trans
        ((iff_of_eq (congrFun h ⟨k,w⟩)).trans (paid g (rec,v) ⟨k,w⟩))
    have stop (j : Fin 3) (x : St) : ∃ z, Executes step (.nil j) x z := ⟨_,rfl⟩
    refine ⟨fun s => ?_,fun s => ?_,fun s => ?_⟩
    · simpa only [tailRuns, stop, runs, and_true] using eq (.cons (.mk g s) (.nil g))
    · simpa only [tailRuns, stop, runs, act, and_true, true_and] using
        eq (.cons (.cross g) (.cons (.mk _ s) (.nil _)))
    · simpa only [tailRuns, stop, runs, act, and_true, true_and] using
        eq (.cons (.cross g) (.cons (.cross _) (.cons (.mk _ s) (.nil _))))
  · rintro ⟨a,b,c⟩
    funext w
    exact propext ((paid _ _ w).trans
      ((threeSuffice w.2 rec u v a b c).trans (paid _ _ w).symm))

theorem sameWeight (g : Fin 3) (rec : Rc → Bool) :
    APFB01.physicalClass (InClass g) (rec,⟨1,0,2,0⟩) =
      APFB01.physicalClass (InClass g) (rec,⟨1,0,-2,0⟩) ∧
    (∀ j, wt ⟨1,0,2,0⟩ j = wt ⟨1,0,-2,0⟩ j) ∧
    wt (relay (relay ⟨1,0,2,0⟩)) 0 = 18 ∧
    wt (relay (relay ⟨1,0,-2,0⟩)) 0 = 2 := by
  refine ⟨Quot.sound ((threeIff g rec _ _).mpr ?_), ?_, ?_, ?_⟩
  · refine ⟨?_,?_,?_⟩ <;> intro s <;> cases s <;> norm_num [SideOpen,relay]
  · intro j
    norm_num [wt]
  · norm_num [wt,relay]
  · norm_num [wt,relay]

/-- Even giving the decoder both initial side weights in addition to all
native future admissions cannot recover the later normalized first share. -/
theorem noShare (g : Fin 3) (rec : Rc → Bool) :
    ¬ ∃ F : NumG → ℂ,
      (∀ u v, APFB01.physicalClass (InClass g) (rec,u) =
        APFB01.physicalClass (InClass g) (rec,v) →
        (∀ j, wt u j = wt v j) → F u = F v) ∧
      (∀ q, F q = wt (relay (relay q)) 0 /
        (wt (relay (relay q)) 0 + wt (relay (relay q)) 1)) := by
  rintro ⟨F,same,formula⟩
  obtain ⟨profile,weights,_,_⟩ := sameWeight g rec
  have e := same _ _ profile weights
  rw [formula,formula] at e
  norm_num [wt,relay] at e

end Seeker.Read221
