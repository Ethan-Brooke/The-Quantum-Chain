import Definitions.Def_APFBridge_OneWayAtAPlaceAsPaper5sFragmentMixturesOfNumbersHeldThereAndWordsReadAtEveryPlaceAndSide
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

set_option autoImplicit false
open APFPaper6.TurnRule3 APFBridge

namespace APFSib.SideReadingIsAProjection

/-- The empty word, which has no making. -/
def emptyMeas : Meas := ⟨[], fun st h => by simp at h⟩

/-- The place itself, as an outcome of the empty word, on side `s`. -/
def here (p : V3) (s : Bool) : Out p emptyMeas := (⟨p, by simp [emptyMeas, reach]⟩, s)

/-- The effect of reading side `s` at the place with nothing run. -/
def sideEff (p : V3) (s : Bool) : Eff p := ⟨emptyMeas, {here p s}⟩

theorem sideEff_true (L : APFOne.Quarter.LinksQ) (p : V3) :
    effOf L p (sideEff p true) = !![1, 0; 0, 0] := by
  ext i j
  simp only [effOf, sideEff, Finset.sum_singleton]
  fin_cases i <;> fin_cases j <;>
    simp [emptyMeas, here, ticks, outer, row, cpart, e1, e2, APFPaper6.MarkGrid.onlyAt,
      APFOne.Mirror.runThrough, Complex.ext_iff]

theorem sideEff_false (L : APFOne.Quarter.LinksQ) (p : V3) :
    effOf L p (sideEff p false) = !![0, 0; 0, 1] := by
  ext i j
  simp only [effOf, sideEff, Finset.sum_singleton]
  fin_cases i <;> fin_cases j <;>
    simp [emptyMeas, here, ticks, outer, row, cpart, e1, e2, APFPaper6.MarkGrid.onlyAt,
      APFOne.Mirror.runThrough, Complex.ext_iff]

/-- **The reading of a place's two sides is a projection-valued measurement**, through any links: each side's
effect is a projection, the two are orthogonal, and they add to one. In quantum theory that is what makes a
measurement intersubjective (Arai, Ono and Umekawa, 2026, after Ozawa). -/
theorem the_side_reading_is_projection_valued (L : APFOne.Quarter.LinksQ) (p : V3) :
    effOf L p (sideEff p true) * effOf L p (sideEff p true) = effOf L p (sideEff p true) ∧
      effOf L p (sideEff p false) * effOf L p (sideEff p false) = effOf L p (sideEff p false) ∧
      effOf L p (sideEff p true) * effOf L p (sideEff p false) = 0 ∧
      effOf L p (sideEff p true) + effOf L p (sideEff p false) = 1 := by
  rw [sideEff_true, sideEff_false]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

end APFSib.SideReadingIsAProjection
