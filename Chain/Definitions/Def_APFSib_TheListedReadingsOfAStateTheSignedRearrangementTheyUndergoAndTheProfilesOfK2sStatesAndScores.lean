/-
APF Foundation Ledger — definitions DRAFT (Sib, 2026-12-19; not gated, not reviewed)
name: APFSib_TheListedReadingsOfAStateTheSignedRearrangementTheyUndergoAndTheProfilesOfK2sStatesAndScores
title: The listed readings of a state, the signed rearrangement they undergo, and the profiles of K2's states and
 scores
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-19 16:33: "Inform the team of our progress and let's get to work", after this
 seat's plan of 16:31 (Sib 612): P11 (record 165) checked against K2's carrier as typed, and record 193's clause "has a
 reverse that is itself a hold" derived from its other clauses, under records 232 and 233.
status: definitions only. Items 1 and 2 are on K2's typed hold (APFPaper5.K2.IsHold); items 3 and 4 on K2's typed
 readout (APFSib.K2Readout.state, twoEnded).
statement: in words.
 1. listedReadings reads dist x: the listed distinctions' readings at x, as one vector.
 2. signedRearrangement sigma flip: on such vectors, each entry read from its rearranged one, turned over where flip
    says; a permutation of the vectors.
 3. stateProfile, scoreProfile: B01 profiles on K2's numbers. stateProfile x holds of (M, r) when the state at x reads
    r on M; scoreProfile x holds of (y, M, r) when the two-ended score from x to y reads r on M.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper5_K2_Hold
import Definitions.Def_APFSib_K2ReadoutTwoEndedScoresOnTheRingWordsAWalkBackOfARunAndAStateAtANumber
import Definitions.Def_APF_B01_DeclaredInput

set_option autoImplicit false

namespace APFSib.CarrierShadow

universe uI uX uD

/-- 1. The listed distinctions' readings at a state, as one vector. -/
def listedReadings {ι : Type uI} {X : Type uX} {D : Type uD} (reads : D → X → Bool) (dist : ι → D) (x : X) :
    ι → Bool :=
  fun i => reads (dist i) x

/-- 2. The signed rearrangement of reading vectors: entry `i` is entry `sigma i`, turned over where `flip i`. -/
def signedRearrangement {ι : Type uI} (sigma : Equiv.Perm ι) (flip : ι → Bool) : Equiv.Perm (ι → Bool) where
  toFun r i := xor (flip i) (r (sigma i))
  invFun r i := xor (flip (sigma.symm i)) (r (sigma.symm i))
  left_inv r := by
    funext i
    simp
  right_inv r := by
    funext i
    simp

/-- 3. The profile of K2's states: the state at `x` reads `r` on `M`. -/
def stateProfile {n : ℕ} (x : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ × ℝ → Prop :=
  fun p => APFSib.K2Readout.state x p.1 = p.2

/-- 3. The profile of K2's two-ended scores from `x`: to `y`, it reads `r` on `M`. -/
def scoreProfile {n : ℕ} (x : Fin n → ℂ) : (Fin n → ℂ) × Matrix (Fin n) (Fin n) ℂ × ℝ → Prop :=
  fun p => APFSib.K2Readout.twoEnded x p.1 p.2.1 = p.2.2

end APFSib.CarrierShadow
