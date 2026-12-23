/-
name: APFSeeker_TwoCasesWithOneListOfComparisons
title: Two cases with one list of comparisons
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 371 (Closet seeker/371), 23 December 2026, 13:47. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: Shot, axis, slots, H, J, pA, eA, pB, eB, shots, signals, anchors, tape. The order kept and the roles left out.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheComparisonOf370FromAnySourceOfTheBit
import Theorems.Thm_APFSeeker_The_guard_the_paid_futures_and_the_field_give_one_and_the_same_bit_and_with_it_the_ordered_reading_is_the_only_one_that_fits_at_every_precision

set_option autoImplicit false

noncomputable section

namespace Seeker.Link371

open Seeker.Bill367

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt

open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

open Seeker.Bill369

open Seeker.Bill370

open APFOne (gTwo cap)

abbrev Shot := Outs 2 × Outs 2

def axis : Rd 2 := (0,false)

def slots : List (Rd 2) := [(0,false),(0,true),(1,false),(1,true)]

def H := high 2

def J := oneMatch axis

def pA : Batch 2 := ([H,H],⟨4,by decide⟩)

def eA : Batch 2 := ([H,J],⟨2,by decide⟩)

def pB : Batch 2 := ([H],⟨3,by decide⟩)

def eB : Batch 2 := ([H,H,J],⟨3,by decide⟩)

/-- The order in readings, followed by the order in referenceBill. -/
def shots (P E : List (Outs 2)) : List Shot := E.flatMap fun e => P.map fun p => (p,e)

def signals (p e : Batch 2) := shots p.1 e.1

def anchors (p e : Batch 2) :=
  shots (List.replicate p.2.val H) (List.replicate e.2.val J)

/-- At each test index take the preparation panel, then the test panel.
Keep every launch and its order. Forget the boundaries between roles. -/
def tape (p e : Batch 2) : List Shot :=
  (signals p e ++ anchors p e) ++
    (slots.flatMap fun i => (p.1 ++ e.1).map fun a => (a,panel axis i))

variable (G : Bool → Bool → ℝ) (obs : ∀ x y, G x y = intensity (seat x) (seat y))

include obs

end Seeker.Link371
