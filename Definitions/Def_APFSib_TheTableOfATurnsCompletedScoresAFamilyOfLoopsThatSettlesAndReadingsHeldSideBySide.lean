/-
name: APFSib_TheTableOfATurnsCompletedScoresAFamilyOfLoopsThatSettlesAndReadingsHeldSideBySide
title: The table of a turn's completed scores, a family of loops that settles, and readings held side by side
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, K3 with the circle exact, Closet 9f074a614, 22 December 2026, on the author's word to him of 11:17, "Let's strengthen the weak spots, esp circle";
 research, carried under record 196. Definitions are placed apart from theorems, in layers. No statement is changed.
status: definitions only.
statement: in words.
 1. table: all of a turn's completed scores, from each single preparation to each single test.
 2. doing, Settles: what the k-th loop of a family does; and a family of loops settles when each completed score, over the reference, settles.
 3. members, many, sideRuns: the members of a larger reading, copies of one reading side by side, and the runs of a family each on its own rings.
 4. knockNum, times: what a family of knocks comes to; and copies of a family of preparations.
 5. circle_is_the_rotations: the circle as the rotations of a real pair.
note: Definitions of the research files named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheTurnWhoseHalfHasAGivenSlopeAndTheMovesOfAContextCanBeListed
import Theorems.Thm_APFSib_a_family_of_at_most_two_N_squared_runs_comes_as_near_as_two_over_N_to_every_turn_and_no_family_of_M_runs_turns_a_ring_by_less_than_the_root_of_two_over_M
import Theorems.Thm_APFSib_K3_on_the_rebuilt_occupant_its_clauses_together_on_the_fragment_of_K1_and_K2_with_the_circle_read_to_any_fineness_as_a_closure
import Definitions.Def_APFSib_TheSignedCountOfOneRingWhatItsFirstOutputShowsTheTurnOfOneRingAndOneRingTurnedAgainstTheOthers
import Definitions.Def_APFSib_CayleysTurnOfAMatrixAndTheSetOfTurnsThatLoopsMake
import Definitions.Def_APFSib_TheGroupOfLoopsAFamilyTakenManyTimesAndACommonTurn
import Definitions.Def_APFSib_AFamilyWalkedBackOneFamilyAfterAnotherALoopAgainstItsReferenceAndTheTurnItMakes
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Sequences
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Analysis.Complex.Circle

set_option autoImplicit false

namespace APFSib.K3OnTheOccupant

section

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun Filter

variable {n : ℕ}

instance : FiniteDimensional ℝ ℂ := Module.Basis.finiteDimensional_of_finite Complex.basisOneI

instance : FiniteDimensional ℝ (Mt n) := inferInstanceAs (FiniteDimensional ℝ (Fin n → Fin n → ℂ))

instance : FirstCountableTopology (Mt n) := inferInstanceAs (FirstCountableTopology (Fin n → Fin n → ℂ))

/-- All of a turn's completed scores, in one table: from each single preparation to each single test. -/
noncomputable def table (n : ℕ) : Mt n →ₗ[ℝ] (Outs n → Outs n → ℝ) where
  toFun Un := fun o p => twoEnded (phases p) (phases o) Un
  map_add' _ _ := by funext o p; simp
  map_smul' _ _ := by funext o p; simp

/-- What the `k`th loop of a family does. -/
def doing (s : ℕ → loopGroup n) (k : ℕ) : Mt n := ((s k : Matrix.unitaryGroup (Fin n) ℂ) : Mt n)

/-- **A family of loops settles** when each completed score, over the reference, settles to some number as the loops get finer. -/
def Settles (s : ℕ → loopGroup n) : Prop := ∀ o p : Outs n, ∃ c : ℝ, Tendsto (fun k => table n (doing s k) o p) atTop (nhds c)

end

section

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun

variable {n : ℕ}

/-- The members of a larger reading, each on its own rings. -/
def members : (k : ℕ) → Outs (rings n k) → List (Outs n)
  | 0, _ => []
  | k + 1, q => (fun x => q (Fin.castAdd (rings n k) x.1, x.2)) :: members k fun x => q (Fin.natAdd n x.1, x.2)

/-- `k` copies of a reading held side by side. -/
def many (p : Outs n) : (k : ℕ) → Outs (rings n k)
  | 0 => fun x => x.1.elim0
  | k + 1 => beside p (many p k)

/-- The runs of a family, each done on its own rings. -/
def sideRuns (f : List (RMove n) → List (Hold n)) : (S : List (List (RMove n))) → List (Hold (rings n S.length))
  | [] => []
  | w :: S => (f w).map (left (rings n S.length)) ++ (sideRuns f S).map (right n)

/-- What a family of knocks comes to. -/
noncomputable def knockNum (A : List ℕ) : ℂ := (A.map fun a => Complex.I ^ a).sum

/-- `k` copies of a family of preparations. -/
def times (k : ℕ) (P : List (Outs n)) : List (Outs n) := (List.replicate k P).flatten

/-- The circle as the rotations of a real pair. -/
noncomputable def circle_is_the_rotations : Circle ≃* Matrix.specialOrthogonalGroup (Fin 2) ℝ where
  toFun z := ⟨!![(z : ℂ).re, -(z : ℂ).im; (z : ℂ).im, (z : ℂ).re], by
    have h : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, Circle.norm_coe]; norm_num
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
    · rw [Matrix.det_fin_two_of]; linarith⟩
  invFun A := ⟨⟨(A : Matrix (Fin 2) (Fin 2) ℝ) 0 0, (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0⟩, by
    have a := (Matrix.mem_specialOrthogonalGroup_iff.1 A.2).1
    have b := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).1 a) 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at b
    refine mem_sphere_zero_iff_norm.2 ?_
    have : Complex.normSq ⟨(A : Matrix (Fin 2) (Fin 2) ℝ) 0 0, (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0⟩ = 1 := by rw [Complex.normSq_mk]; exact b
    rw [Complex.normSq_eq_norm_sq] at this
    nlinarith [norm_nonneg (⟨(A : Matrix (Fin 2) (Fin 2) ℝ) 0 0, (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0⟩ : ℂ)]⟩
  left_inv z := by apply Circle.ext; apply Complex.ext <;> simp
  right_inv A := by
    have a := Matrix.mem_specialOrthogonalGroup_iff.1 A.2
    have o := (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).1 a.1
    have d := a.2
    have b := congrFun (congrFun o 0) 0
    have c := congrFun (congrFun o 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at b c
    rw [Matrix.det_fin_two] at d
    set M := (A : Matrix (Fin 2) (Fin 2) ℝ)
    apply Subtype.ext
    ext i j; fin_cases i <;> fin_cases j <;> simp
    · show -M 1 0 = M 0 1
      linear_combination (M 0 1) * b - M 0 0 * c + M 1 0 * d
    · show M 0 0 = M 1 1
      linear_combination (M 1 1) * b - M 1 0 * c - M 0 0 * d
  map_mul' z w := by
    apply Subtype.ext
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

end

end APFSib.K3OnTheOccupant
