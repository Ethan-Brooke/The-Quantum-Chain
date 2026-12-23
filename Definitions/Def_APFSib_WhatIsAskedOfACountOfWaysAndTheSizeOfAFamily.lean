/-
name: APFSib_WhatIsAskedOfACountOfWaysAndTheSizeOfAFamily
title: What is asked of a count of ways, and the size of a family
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the weak links one by one, Closet 827903b6e, 22 December 2026, on the author's word to him of 19:08, "Back to work - let's strengthen the weak links"; research, carried under
 record 196. Definitions are placed apart from theorems. One bound letter is renamed, as the gate asks. No statement is changed.
status: definitions only.
statement: in words.
 Counts: three conditions on a number for each family of ways. keeps: merged runs whose matrix is a turn do not change it. look: the parts, ring by ring, come to the whole.
 nothing: no ways come to nought. A definition of what is asked, and no claim that anything has it. sizeOf: a family's number against itself. onRing, onAll, tilt: a family read on
 one ring, one ring's way read on all, and two ways for each, turned so that they meet on the first ring alone.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_WheelsInGearAndTheAnswerOfTheWholeThatSaysAString
import Theorems.Thm_APFSib_with_one_wheel_for_each_member_set_in_gear_the_marks_grow_only_as_the_record_does_and_an_answer_of_share_nought_never_comes

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

variable {n : ℕ}

/-- The ways, as they read on ring `r` alone. -/
def onRing (r : Fin n) (F : List (Outs n)) : List (Outs 1) := F.map fun o p => o (r, p.2)

/-- **What is asked of a count.** `Q` gives a number to every finite family of ways, on any number of rings.
`keeps`: a process that keeps no record, and keeps the table of completed scores, does not change it.
`look`: ask which ring, and keep the record; the parts come to the whole.
`nothing`: no ways come to nothing. -/
structure Counts (Q : ∀ n : ℕ, List (Outs n) → ℝ) : Prop where
  keeps : ∀ n (L : ℕ) (S : Branch n) (F G : List (Outs n)), 1 ≤ L → (does L S)ᴴ * does L S = 1 → does L S *ᵥ famNum F = famNum G → Q n F = Q n G
  look : ∀ n (F : List (Outs n)), Q n F = ∑ r, Q 1 (onRing r F)
  nothing : Q 1 [] = 0

/-- The size of a family of ways: its number against itself. -/
noncomputable def sizeOf (F : List (Outs n)) : ℝ := (star (famNum F) ⬝ᵥ famNum F).re

namespace Counts

variable {Q : ∀ n : ℕ, List (Outs n) → ℝ} (h : Counts Q)

include h

end Counts

/-- One way on one ring, read on `m` rings the same. -/
def onAll (m : ℕ) (o : Outs 1) : Outs m := fun p => o (0, p.2)

/-- Two ways for each. One is the same on every ring. The other is a quarter turn on at the first ring, and reversed at the rest. -/
def tilt (m : ℕ) (P : List (Outs 1)) : List (Outs m) :=
  P.flatMap fun o => [onAll m o, fun p => if (p.1 : ℕ) = 0 then cknock o (0, p.2) else !o (0, p.2)]

namespace Counts

variable {Q : ∀ n : ℕ, List (Outs n) → ℝ} (h : Counts Q)

include h

end Counts

variable (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

end APFSib.ClosingOnTheOccupant
