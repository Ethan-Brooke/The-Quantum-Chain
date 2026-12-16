/-
APF Foundation Ledger — private research, Seeker 206
name: APFSeeker_TheFreeWalkWithOneConstantLocalMatrixAndACommonRealPropagationCoefficient
title: A common real propagation coefficient and an arbitrary local correction to the free walk
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 194, Sib's E4 half turn and Builder pass 760 on the two hands.
statement: A common real propagation coefficient and an arbitrary local correction to the free walk. The physical application uses the supplied original receiver only. The matrix conditions are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoHandColumnOfTheOriginalSignsAndEvenSquaresOfTheGenerator

set_option autoImplicit false

namespace Seeker.Mass206

open APFOne APFPaper1.Continuation APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Interface149 (eight)
open Seeker.Time185 Seeker.Frame194
open APFPaper6.TurnRule3 (Num4)
open APFSib.TwoModulators (halfTurnRenaming)
open APFOne.DiracWalk Matrix
open scoped ComplexConjugate

abbrev Mom := ℝ × ℝ × ℝ

noncomputable def free (p : Mom) : M4 := diracRound 0 p 1

/-- The correction is unrestricted. Multiplication by i is a change of variable. -/
def offer (c : ℝ) (M W : M4) : M4 := (c : ℂ) • W - Complex.I • M

def Fits (T : M4) : Prop := Tᴴ * T = 1

noncomputable def xP (t : ℝ) : Mom := (t,0,0)
noncomputable def yP (t : ℝ) : Mom := (0,t,0)
noncomputable def zP (t : ℝ) : Mom := (0,0,t)

def EightChecks (c : ℝ) (M : M4) : Prop :=
  Fits (offer c M (free (0,0,0))) ∧ Fits (offer c M (free (xP Real.pi))) ∧
    ∀ f ∈ [xP,yP,zP], Fits (offer c M (free (f (Real.pi/2)))) ∧
      Fits (offer c M (free (f (-(Real.pi/2)))))

end Seeker.Mass206
