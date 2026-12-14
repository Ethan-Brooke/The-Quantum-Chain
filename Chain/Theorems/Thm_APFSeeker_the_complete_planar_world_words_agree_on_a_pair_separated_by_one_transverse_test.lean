/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 139
name: APFSeeker_the_complete_planar_world_words_agree_on_a_pair_separated_by_one_transverse_test
title: The complete planar world-word grammar agrees in the plane on a reflected pair
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 139 at 87a9ab9d8ee7f31488adacdef21f203220aca9e7; original declarations in WorldArrow139; Builder pass 608, section 3.
statement: The complete planar world-word grammar agrees in the plane on a reflected pair. A common transverse test distinguishes them.
-/
import Definitions.Def_APFSeeker_PlanarWorldWordsAndTheirTransverseControl
import Theorems.Thm_APFSeeker_planar_words_preserve_the_reflected_reading_and_a_transverse_tick_separates_it

set_option autoImplicit false

namespace Seeker.WorldArrow139

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links
open APFOne.Mirror APFOne.AWaysCarrying APFOne.TheHandOfAPlace Seeker.Arrow139

private theorem localKnock (q : V3) (hq : q.z = 0) (f : V3 → Num4) :
    knockAtW q (seenOtherSide f) = seenOtherSide (knockAtW q f) := by
  funext p
  have hz : -p.z = q.z ↔ p.z = q.z := by simp [hq]
  simp only [knockAtW, seenOtherSide, throughPlane, hz]

/-- No word in the complete planar row-492 grammar distinguishes reflected fields in-plane. -/
theorem planarWorldRun (L : APFOne.Quarter.LinksQ)
    (link : ∀ k p, L k (throughPlane p) = L k p) (w : List WorldStep)
    (plane : ∀ a ∈ w, inPlane a) (f : V3 → Num4) :
    runW L w (seenOtherSide f) = seenOtherSide (runW L w f) := by
  induction w generalizing f with
  | nil => rfl
  | cons a w ih =>
    have tail : ∀ t ∈ w, inPlane t := fun t ht => plane t (List.mem_cons_of_mem _ ht)
    have head := plane a List.mem_cons_self
    cases a with
    | tick k =>
      have one := planarRun L link [.tick k] (by simpa only [List.mem_singleton,
        forall_eq, planar, inPlane] using head) f
      change tickThrough k (L k) (seenOtherSide f) =
        seenOtherSide (tickThrough k (L k) f) at one
      simp only [runW, one, ih tail]
    | make q s =>
      have one := planarRun L link [.make q s] (by simpa only [List.mem_singleton,
        forall_eq, planar, inPlane] using head) f
      change makeW q s (seenOtherSide f) = seenOtherSide (makeW q s f) at one
      simp only [runW, one, ih tail]
    | knock => exact ih tail (fun p => iTurn (f p))
    | knockAt q => simp only [runW, localKnock q head, ih tail]

theorem tubeAtPlane (w : List WorldStep) (hw : ∀ a ∈ w, inPlane a) (f : V3 → Num4)
    (p : V3) (hp : p.z = 0) :
    runW tubeLinks w (seenOtherSide f) p = runW tubeLinks w f p := by
  rw [planarWorldRun tubeLinks (fun _ _ => rfl) w hw]
  have fix : throughPlane p = p := by cases p; simp_all [throughPlane]
  exact congrArg (runW tubeLinks w f) fix

/-- With the same signed incoming pulse on opposite sides, the first transverse tick
    and the same local knock separate two fields invisible to all planar world words. -/
theorem actualWorldControl :
    (∀ w : List WorldStep, (∀ a ∈ w, inPlane a) → ∀ p : V3, p.z = 0 →
      runW tubeLinks w (seenOtherSide incoming) p = runW tubeLinks w incoming p) ∧
    runW tubeLinks [.tick 2, .knockAt home] incoming home = ⟨0,2,0,0⟩ ∧
    runW tubeLinks [.tick 2, .knockAt home] (seenOtherSide incoming) home = ⟨0,0,0,0⟩ :=
  ⟨fun w hw p hp => tubeAtPlane w hw incoming p hp, by decide, by decide⟩

end Seeker.WorldArrow139
