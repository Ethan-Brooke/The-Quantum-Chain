/-
APF Foundation Ledger — private research, Seeker 206
name: APFSeeker_the_free_Weyl_walk_reaches_the_eight_signed_axis_and_rest_matrices
title: Eight momenta of the exact free walk give both signs of rest and of each of the three kinetic axes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 194, Sib's E4 half turn and Builder pass 760 on the two hands.
statement: Eight momenta of the exact free walk give both signs of rest and of each of the three kinetic axes. The physical application uses the supplied original receiver only. The matrix conditions are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheFreeWalkWithOneConstantLocalMatrixAndACommonRealPropagationCoefficient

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

theorem rest : free (0,0,0) = 1 ∧ free (xP Real.pi) = -1 := by
  simp [free,diracRound,kC,xP,roundM,roundBackM,stepM,fromBlocks_one]
  simpa only [neg_zero,fromBlocks_one] using (fromBlocks_neg (1 : M2) 0 0 (1 : M2)).symm

theorem xStep :
    free (xP (Real.pi/2)) = (-Complex.I) • alphaM gX ∧
    free (xP (-(Real.pi/2))) = -((-Complex.I) • alphaM gX) := by
  simp [free,diracRound,kC,xP,roundM,roundBackM,stepM,alphaM,
    fromBlocks_neg,fromBlocks_smul]

theorem yStep :
    free (yP (Real.pi/2)) = (-Complex.I) • alphaM gY ∧
    free (yP (-(Real.pi/2))) = -((-Complex.I) • alphaM gY) := by
  simp [free,diracRound,kC,yP,roundM,roundBackM,stepM,alphaM,
    fromBlocks_neg,fromBlocks_smul]

theorem zStep :
    free (zP (Real.pi/2)) = (-Complex.I) • alphaM gZ ∧
    free (zP (-(Real.pi/2))) = -((-Complex.I) • alphaM gZ) := by
  simp [free,diracRound,kC,zP,roundM,roundBackM,stepM,alphaM,
    fromBlocks_neg,fromBlocks_smul]

end Seeker.Mass206
