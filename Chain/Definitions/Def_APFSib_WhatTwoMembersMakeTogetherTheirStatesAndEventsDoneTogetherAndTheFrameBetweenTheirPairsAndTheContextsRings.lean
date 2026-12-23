/-
name: APFSib_WhatTwoMembersMakeTogetherTheirStatesAndEventsDoneTogetherAndTheFrameBetweenTheirPairsAndTheContextsRings
title: What two members make together, their states and events done together, and the frame between their pairs and the context's rings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the closing theorem on the rebuilt occupant, Closet d8a13b846, 22 December 2026, on the author's word to him of 15:37, "It's discharged what's next";
 research, carried under record 196. Definitions are placed apart from theorems, in layers. No statement is changed.
status: definitions only.
statement: in words.
 both: the two matrices made together. pairsKept, branchOfBoth, eventOfBoth: states, branches and events of each, done together. frame: pairs of rings to the context's.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Theorems.Thm_APFSib_every_density_every_finite_measurement_and_every_channel_is_approached_by_the_fragments_states_questions_and_changes_so_the_far_end_as_ruled_holds

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder Kronecker TensorProduct

variable {m n : ℕ}

/-- What the two members' matrices make together. -/
noncomputable def both (X : Matrix (Fin m) (Fin m) ℂ) (Y : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin (m * n)) (Fin (m * n)) ℂ := inFirst n X * inSecond m Y

/-- Families of the one member with families of the other, both records kept. -/
def pairsKept (F : List (List (Outs m))) (G : List (List (Outs n))) : List (List (Outs (m * n))) := F.flatMap fun P => G.map (pairs P)

/-- A branch of each, run together: the first member's run at every index of the second, and the second's at every index of the first. -/
def branchOfBoth (S : Branch m) (S' : Branch n) : Branch (m * n) := through (S.map (firstRun n)) (S'.map (secondRun m)) [[]]

/-- An event of each, run together, both records kept. -/
def eventOfBoth (E : Event m) (E' : Event n) : Event (m * n) := E.flatMap fun S => E'.map (branchOfBoth S)

variable (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

/-- The frame between the pairs of rings and the context's own. -/
noncomputable def frame (m n : ℕ) : Matrix (Fin m × Fin n) (Fin (m * n)) ℂ := (1 : Matrix (Fin (m * n)) (Fin (m * n)) ℂ).submatrix ringAt id

end APFSib.ClosingOnTheOccupant
