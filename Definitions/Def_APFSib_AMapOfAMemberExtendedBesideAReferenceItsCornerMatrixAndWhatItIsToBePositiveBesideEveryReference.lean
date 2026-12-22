/-
name: APFSib_AMapOfAMemberExtendedBesideAReferenceItsCornerMatrixAndWhatItIsToBePositiveBesideEveryReference
title: A map of a member extended beside a reference, its corner matrix, and what it is to be positive beside every reference
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, K5 on the rebuilt occupant, Closet 092e29669, 22 December 2026, on the author's word to him of 14:51, "Yes, let's close K5 next.";
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. Maps, blockAt, withReference: maps of a member's readouts, a joint readout between two of the reference's rings, and the extension.
 2. conjBy, KeepsPositive, CompletelyPositive, IsSumOfConjugations. same, choi: the corner matrix. transposed: the mirror.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Mathlib.Analysis.Matrix.Spectrum
import Theorems.Thm_APFSib_K4_on_the_rebuilt_occupant_its_four_clauses_together_for_two_members_of_one_context_of_held_rings_read_against_ring_0

set_option autoImplicit false

namespace APFSib.K5OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant

open scoped TensorProduct ComplexOrder

variable {k n : ℕ}

/-- The maps of a member's readouts. -/
abbrev Maps (n : ℕ) := Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ

/-- What a joint readout has between the reference's rings `i` and `i'`: a readout of the member. -/
def blockAt (Z : Matrix (Fin (k * n)) (Fin (k * n)) ℂ) (i i' : Fin k) : Matrix (Fin n) (Fin n) ℂ :=
  of fun a b => Z (ringAt (i, a)) (ringAt (i', b))

/-- **A map of the member, extended by leaving a reference of `k` rings as it is.** -/
def withReference (k : ℕ) (Φ : Maps n) : Maps (k * n) where
  toFun Z := of fun r s => Φ (blockAt Z (ringAt.symm r).1 (ringAt.symm s).1) (ringAt.symm r).2 (ringAt.symm s).2
  map_add' Z Z' := by
    ext r s
    have : ∀ i i', blockAt (Z + Z') i i' = blockAt Z i i' + blockAt Z' i i' := fun _ _ => rfl
    simp [this]
  map_smul' c Z := by
    ext r s
    have : ∀ i i', blockAt (c • Z) i i' = c • blockAt Z i i' := fun _ _ => rfl
    simp [this]

/-- Conjugation by a matrix. -/
def conjBy (K : Matrix (Fin n) (Fin n) ℂ) : Maps n where
  toFun X := K * X * Kᴴ
  map_add' X Y := by rw [mul_add, add_mul]
  map_smul' c X := by rw [RingHom.id_apply, mul_smul_comm, smul_mul_assoc]

/-- A map that keeps every positive readout positive. -/
def KeepsPositive (Φ : Maps n) : Prop := ∀ Z : Matrix (Fin n) (Fin n) ℂ, Z.PosSemidef → (Φ Z).PosSemidef

/-- Positive with a reference of every size left as it is. -/
def CompletelyPositive (Φ : Maps n) : Prop := ∀ k : ℕ, KeepsPositive (withReference k Φ)

/-- A finite sum of conjugations. -/
def IsSumOfConjugations (Φ : Maps n) : Prop := ∃ (r : ℕ) (K : Fin r → Matrix (Fin n) (Fin n) ℂ), Φ = ∑ α, conjBy (K α)

/-- The number that is one where the reference's ring and the member's are the same, and nought elsewhere. -/
def same (n : ℕ) : Fin (n * n) → ℂ := fun r => if (ringAt.symm r).1 = (ringAt.symm r).2 then 1 else 0

/-- What the extended map makes of it. -/
def choi (Φ : Maps n) : Matrix (Fin (n * n)) (Fin (n * n)) ℂ := withReference n Φ (vecMulVec (same n) (star (same n)))

/-- Transposition of the member's readouts. -/
def transposed (n : ℕ) : Maps n where
  toFun X := Xᵀ
  map_add' _ _ := transpose_add _ _
  map_smul' _ _ := transpose_smul _ _

end APFSib.K5OnTheOccupant
