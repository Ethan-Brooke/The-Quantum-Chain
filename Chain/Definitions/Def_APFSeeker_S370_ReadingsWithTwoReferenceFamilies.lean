/-
name: APFSeeker_S370_ReadingsWithTwoReferenceFamilies
title: Readings with two reference families
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 370, 23 December 2026. Master 0811e95c2905, BASIS 71, and Seeker 367 and 369. Closet seeker/370, message 370; research, carried under record 196. The body is as filed; the title and status lines are the builder's.
status: definitions only.
statement: A finite preparation with a separate price reference, the graph of billed experiments and its closure.
note: Bears on P11, which stays counted. Rebuilt listed rings. Each offered comparison uses its own launch with its whole charge.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258. The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_every_matrix_has_an_account_of_whole_comparison_prices_and_every_entry_has_a_paying_word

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

abbrev Batch (n : ℕ) := List (Outs n) × {k : ℕ // 0 < k}

def again (p : Batch n) : Batch n := (p.1 ++ p.1, p.2)

def oneMatch (j : Rd n) : Outs n := fun i => decide (i = j)

variable (m : Made) (δ : NNReal) (C : ℕ → NNReal)

/-- Reference preparations and reference tests have their own multiplicities.
The reference sums the actual uncentered prices, with one output in agreement. -/
noncomputable def referenceBill (j : Rd n) (p e : Batch n) : ℝ :=
  ((List.replicate e.2.val (oneMatch j)).map fun b =>
    ((List.replicate p.2.val (high n)).map fun a => paidMax m δ C a [] b).sum).sum

/-- The unit is a reference count. It is independent of the length of the signal list. -/
noncomputable def point (j : Rd n) (p : Batch n) : Fin n → ℂ :=
  ((p.2.val : ℝ)⁻¹) • fromBills m δ C j p.1

noncomputable def compareAt (j : Rd n) (w : List (RMove n)) (p e : Batch n) : ℝ :=
  readings m δ C p.1 e.1 w / referenceBill m δ C j p e

abbrev Triple (n : ℕ) := ((Fin n → ℂ) × (Fin n → ℂ)) × ℝ

def samples (j : Rd n) (w : List (RMove n)) : Set (Triple n) :=
  {t | ∃ p e, t = ((point m δ C j p, point m δ C j e), compareAt m δ C j w p e)}

/-- A record of three real data items to every finite precision. No infinite run. -/
def approaches (j : Rd n) (w : List (RMove n)) (x y : Fin n → ℂ) (r : ℝ) : Prop :=
  ((x,y),r) ∈ closure (samples m δ C j w)

/-- Read out the two real signed counts of each ring from its coordinates. -/
noncomputable def signs (x : Fin n → ℂ) (i : Rd n) : ℝ :=
  if i.2 then -(x i.1).re - (x i.1).im else -(x i.1).re + (x i.1).im

/-- Arithmetic used to bound the raw bills after the gates have moved. -/
noncomputable def tally (w : List (RMove n)) (x y : Fin n → ℂ) : ℝ :=
  (∑ i, signs (ract w *ᵥ x) i * signs y i) / 2

end Seeker.Bill370
