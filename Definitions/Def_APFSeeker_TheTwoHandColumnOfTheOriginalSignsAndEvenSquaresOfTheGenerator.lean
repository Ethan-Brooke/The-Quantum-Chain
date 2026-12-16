/-
APF Foundation Ledger — private research, Seeker 206
name: APFSeeker_TheTwoHandColumnOfTheOriginalSignsAndEvenSquaresOfTheGenerator
title: A signed column from two reached cuts and the squared generator at opposite momenta
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 194, Sib's E4 half turn and Builder pass 760 on the two hands.
statement: A signed column from two reached cuts and the squared generator at opposite momenta. The physical application uses the supplied original receiver only. The matrix conditions are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFOne_TheWalksMapsAsMatricesTheRoundAndItsReverseTheDiracRoundCouplingTheTwoHandsByAMassAngleTheDiracHamiltonianAndItsEvolution
import Theorems.Thm_APFSeeker_the_original_trial_supports_the_frame_and_both_endpoint_readings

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

abbrev Spinor := Fin 2 → ℂ
abbrev Column := Fin 2 ⊕ Fin 2 → ℂ

def asSpinor (q : Num4) : Spinor :=
  ![(q.r : ℂ) + Complex.I * q.x, (q.y : ℂ) + Complex.I * q.z]

def split (v w : Spinor) : Column := Sum.elim v w

def twin (v : Spinor) : Column := split v (-v)

/-- This column compares two cuts of one history. It is not a new raw Room variable. -/
def cuts (s : Room) : Column :=
  split (asSpinor (reading s)) (asSpinor (reading (mirror^[4] s)))

def OnTwin (u : Column) : Prop := ∀ j, u (.inr j) = -u (.inl j)

/-- A condition to test, not an installed symmetry of the physical record. -/
def EvenSquare (M A : M4) : Prop :=
  (M + A) * (M + A) = (M - A) * (M - A)

def AxisEven (M : M4) : Prop :=
  EvenSquare M (alphaM gX) ∧ EvenSquare M (alphaM gY) ∧ EvenSquare M (alphaM gZ)

def blockMix (b c : ℂ) : M4 :=
  Matrix.fromBlocks (0 : M2) (b • (1 : M2)) (c • (1 : M2)) (0 : M2)

end Seeker.Mass206
