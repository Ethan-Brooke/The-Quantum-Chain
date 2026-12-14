/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 139
name: APFSeeker_planar_words_preserve_the_reflected_reading_and_a_transverse_tick_separates_it
title: Reflection commutes with the specified planar operations
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 139 at 87a9ab9d8ee7f31488adacdef21f203220aca9e7; original declarations in Arrow139; Builder pass 608, section 3.
statement: Reflection commutes with the specified planar operations. A named transverse tick separates the calibrated fields.
-/
import Definitions.Def_APFSeeker_PlanarWordsAndReflectedCalibrationFields

set_option autoImplicit false

namespace Seeker.Arrow139

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links
open APFOne.Mirror APFOne.TubeForm APFOne.Quarter

private theorem twice (p : V3) : throughPlane (throughPlane p) = p := by
  cases p; simp [throughPlane]

private theorem atPlane (p : V3) (h : p.z = 0) : throughPlane p = p := by
  cases p; simp_all [throughPlane]

private theorem tickCommutes (L : LinksQ) (link : ∀ k p, L k (throughPlane p) = L k p)
    (k : Fin 3) (plane : k = 0 ∨ k = 1) (f : V3 → Num4) :
    tickThrough k (L k) (seenOtherSide f) = seenOtherSide (tickThrough k (L k) f) := by
  funext p
  rcases plane with rfl | rfl
  · have h := link 0 (behind 0 p)
    change L 0 (behind 0 (throughPlane p)) = L 0 (behind 0 p) at h
    simp only [seenOtherSide, tickThrough, h, link]
    rfl
  · have h := link 1 (behind 1 p)
    change L 1 (behind 1 (throughPlane p)) = L 1 (behind 1 p) at h
    simp only [seenOtherSide, tickThrough, h, link]
    rfl

private theorem makeCommutes (q : V3) (plane : q.z = 0) (s : Bool) (f : V3 → Num4) :
    APFOne.AtAPlace.makeAt q s (seenOtherSide f) =
      seenOtherSide (APFOne.AtAPlace.makeAt q s f) := by
  funext p
  have iff : throughPlane p = q ↔ p = q := by
    constructor
    · intro h
      simpa only [twice, atPlane q plane] using congrArg throughPlane h
    · rintro rfl
      exact atPlane _ plane
  simp only [APFOne.AtAPlace.makeAt, onlyAt, seenOtherSide, iff, atPlane q plane]

/-- All planar words, including the actual common knock, commute with turning the
    transverse coordinate over while keeping every field component in its original convention. -/
theorem planarRun (L : LinksQ) (link : ∀ k p, L k (throughPlane p) = L k p)
    (w : List OneStep) (allPlane : ∀ a ∈ w, planar a) (f : V3 → Num4) :
    runThrough L w (seenOtherSide f) = seenOtherSide (runThrough L w f) := by
  induction w generalizing f with
  | nil => rfl
  | cons a w ih =>
    have tail : ∀ t ∈ w, planar t := fun t ht => allPlane t (List.mem_cons_of_mem _ ht)
    have head := allPlane a List.mem_cons_self
    cases a with
    | tick k => simp only [runThrough, tickCommutes L link k head, ih tail]
    | make q s => simp only [runThrough, makeCommutes q head, ih tail]
    | knock => exact ih tail (fun p => iTurn (f p))

/-- The actual turned tube array has this reflection on every planar reading at every plane site. -/
theorem planarTubeAt (w : List OneStep) (ok : ∀ a ∈ w, planar a) (f : V3 → Num4)
    (p : V3) (plane : p.z = 0) :
    runThrough tubeFormLinks w (seenOtherSide f) p = runThrough tubeFormLinks w f p := by
  rw [planarRun tubeFormLinks (fun _ _ => rfl) w ok]
  exact congrArg (runThrough tubeFormLinks w f) (atPlane p plane)

/-- The tube's actual square twist is unchanged at the two depths. The same common knock
    followed by the same third-axis tick sends one calibration pulse up and another down. -/
theorem transverseControl :
    loopCount tubeFormLinks 0 1 up = 1 ∧ loopCount tubeFormLinks 0 1 down = 1 ∧
    runThrough tubeFormLinks [.knock,.tick 2] toward up = ⟨0,2,0,0⟩ ∧
    runThrough tubeFormLinks [.knock,.tick 2] toward down = ⟨0,0,0,0⟩ ∧
    runThrough tubeFormLinks [.knock,.tick 2] away up = ⟨0,0,0,0⟩ ∧
    runThrough tubeFormLinks [.knock,.tick 2] away down = ⟨0,0,0,2⟩ := by decide

/-- The very same calibrated incoming number at two reflected sites gives equal readings
    at every plane site after every planar word. Adding one third-axis tick distinguishes
    the two at the origin after the same knock, with links and signed turn held fixed. -/
theorem firstTransverseRead :
    (∀ w : List OneStep, (∀ a ∈ w, planar a) → ∀ p : V3, p.z = 0 →
       runThrough tubeFormLinks w (seenOtherSide offPlane) p =
       runThrough tubeFormLinks w offPlane p) ∧
    runThrough tubeFormLinks [.knock,.tick 2] offPlane origin = ⟨0,2,0,0⟩ ∧
    runThrough tubeFormLinks [.knock,.tick 2] (seenOtherSide offPlane) origin = ⟨0,0,0,0⟩ :=
  ⟨fun w hw p hp => planarTubeAt w hw offPlane p hp, by decide, by decide⟩

end Seeker.Arrow139
