/-
name: APFSeeker_S370_TwoFiniteTablesForTheDisputedPair
title: Two finite tables for the disputed pair
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 370, 23 December 2026. Master 0811e95c2905, BASIS 71, and Seeker 367 and 369. Closet seeker/370, message 370; research, carried under record 196. The body is as filed; the title and status lines are the builder's.
status: definitions only.
statement: The two disputed ends have finite lists built from two settings apiece. Their reference lists have ten and twenty-six members.
note: Bears on P11, which stays counted. Rebuilt listed rings. Each offered comparison uses its own launch with its whole charge.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258. The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_S370_ReadingsWithTwoReferenceFamilies

set_option autoImplicit false

namespace Seeker.Bill370
open Seeker.Bill367
open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant
open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings
open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld
open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt
open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

open Seeker.Bill369

variable {n : ℕ}

def plain : Outs 2 := fun _ => false

def switched : Outs 2 := fun i => decide (i.1 = 0)

def block (a b : ℕ) : List (Outs 2) :=
  List.replicate a plain ++ List.replicate b switched

def firstBatch : Batch 2 := (block 7 1, ⟨10, by decide⟩)
def secondBatch : Batch 2 := (block 17 7, ⟨26, by decide⟩)

noncomputable def firstEnd : Fin 2 → ℂ := ![⟨3/5,0⟩,⟨4/5,0⟩]
noncomputable def secondEnd : Fin 2 → ℂ := ![⟨5/13,0⟩,⟨12/13,0⟩]

/-- The uncentered total over the original launches. -/
noncomputable def gross (m : Made) (δ : NNReal) (C : ℕ → NNReal) (P E : List (Outs n)) : ℝ :=
  (E.map fun e => (P.map fun p => paidMax m δ C p [] e).sum).sum

end Seeker.Bill370
