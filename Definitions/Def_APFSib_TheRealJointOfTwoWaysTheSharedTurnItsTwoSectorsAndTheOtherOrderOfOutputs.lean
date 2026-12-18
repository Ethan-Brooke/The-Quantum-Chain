/-
APF Foundation Ledger — definition node DRAFT (Sib, 2026-12-17; not gated, not reviewed)
name: APFSib_TheRealJointOfTwoWaysTheSharedTurnItsTwoSectorsAndTheOtherOrderOfOutputs
title: The real joint of two ways (a four by four array of whole numbers, one index for each way's four outputs),
 the knock on one way's outputs, the shared turn, P10's sector and the conjugate sector, two readings of a sector as
 a joint of the chain, the other order of a way's two outputs, and the gauge changes of one shared link field and of
 each way's own
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-17 17:11: "lets return to our atoms in the seam"; 17:15: "yes", to this seat's
 proposal: test whether one link field read by both ways, with record 200's one order of outputs, gives P10 (Sib 561's
 lead).
status: SUPPLIED definitions, this seat's. The chain's joint (APFPaper6.TwoWays.Joint2, made by pairOf) is complex in
 both ways at once: P10 is built into its type. To test P10 the joint is taken here over the whole numbers instead:
 an array X with X i j for the first way's output i and the second way's output j (outputs r, x, y, z of a two-part
 number). knockM is the common quarter turn of one way's number (APFPaper6.TwoWays.quarter) as an array. Turning the
 first way is knockM * X; turning the second is X * knockMᵀ. The shared turn turns both: knockM * X * knockMᵀ. P10's
 sector: turning either way is the same. The conjugate sector: turning one is turning the other back.
statement: knockM, vec, plainPair, sharedTurn, InP10Sector, InConjSector, readP10, readConj, bar, swapOrder,
 sharedGauge, ownGauge, size.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_TwoWaysAtAPlace
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation

set_option autoImplicit false

namespace APFSib.TheSharedTurnAndTheTwoSectors

open APFPaper6.TurnRule3 Matrix

/-- The common quarter turn of one way's number, as an array on its four outputs r, x, y, z. -/
def knockM : Matrix (Fin 4) (Fin 4) ℤ := !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]

/-- A way's number as its four outputs. -/
def vec (b : Num4) : Fin 4 → ℤ := ![b.r, b.x, b.y, b.z]

/-- The plain pair of two ways' numbers, over the whole numbers: first way's output times second way's. -/
def plainPair (a b : Num4) : Matrix (Fin 4) (Fin 4) ℤ := vecMulVec (vec a) (vec b)

/-- The shared turn: both ways turned a quarter at once. -/
def sharedTurn (X : Matrix (Fin 4) (Fin 4) ℤ) : Matrix (Fin 4) (Fin 4) ℤ := knockM * X * knockMᵀ

/-- P10's sector: turning the first way is turning the second. -/
def InP10Sector (X : Matrix (Fin 4) (Fin 4) ℤ) : Prop := knockM * X = X * knockMᵀ

/-- The conjugate sector: turning the first way is turning the second back. -/
def InConjSector (X : Matrix (Fin 4) (Fin 4) ℤ) : Prop := knockM * X = -(X * knockMᵀ)

/-- A joint of the chain read off an array: rows r and y of the first way, as Gaussian parts over the second way. -/
def readP10 (X : Matrix (Fin 4) (Fin 4) ℤ) : APFPaper6.TwoWays.Joint2 :=
  (⟨X 0 0, X 0 1, X 0 2, X 0 3⟩, ⟨X 2 0, X 2 1, X 2 2, X 2 3⟩)

/-- The same rows read with the second way's parts conjugated. -/
def readConj (X : Matrix (Fin 4) (Fin 4) ℤ) : APFPaper6.TwoWays.Joint2 :=
  (⟨X 0 0, -X 0 1, X 0 2, -X 0 3⟩, ⟨X 2 0, -X 2 1, X 2 2, -X 2 3⟩)

/-- A number with both of its parts conjugated. -/
def bar (b : Num4) : Num4 := ⟨b.r, -b.x, b.y, -b.z⟩

/-- A way's two outputs of each part read in the other order. -/
def swapOrder : Matrix (Fin 4) (Fin 4) ℤ := !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]

/-- A gauge change of one link field read by both ways: k p quarter turns at each place p, on both ways. -/
def sharedGauge {ι : Type} (k : ι → ℕ) (F : ι → ι → Matrix (Fin 4) (Fin 4) ℤ) (p q : ι) :
    Matrix (Fin 4) (Fin 4) ℤ :=
  knockM ^ (k p) * F p q * (knockM ^ (k q))ᵀ

/-- A gauge change of each way's own link field: k1 on the first way, k2 on the second. -/
def ownGauge {ι : Type} (k1 k2 : ι → ℕ) (F : ι → ι → Matrix (Fin 4) (Fin 4) ℤ) (p q : ι) :
    Matrix (Fin 4) (Fin 4) ℤ :=
  knockM ^ (k1 p) * F p q * (knockM ^ (k2 q))ᵀ

/-- The size of an array: the sum of the squares of its entries. -/
def size (X : Matrix (Fin 4) (Fin 4) ℤ) : ℤ := ∑ i, ∑ j, X i j * X i j

end APFSib.TheSharedTurnAndTheTwoSectors
