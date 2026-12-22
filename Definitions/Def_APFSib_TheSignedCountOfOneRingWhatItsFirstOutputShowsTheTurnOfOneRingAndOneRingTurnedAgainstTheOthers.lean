/-
name: APFSib_TheSignedCountOfOneRingWhatItsFirstOutputShowsTheTurnOfOneRingAndOneRingTurnedAgainstTheOthers
title: The signed count of one ring, what its first output shows, the turn of one ring, and one ring turned against the others
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, K3 on the rebuilt occupant, Closet 20b1b7c8e, 22 December 2026, on the author's word to him of 10:54, "K2 is discharged. Let's roll on
 k3!"; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. signOf, signedCount: one for an unmarked first output and minus one for a marked; and the sum over a family.
 2. shown: the part of a ring's number that its first output shows.
 3. SectorTurn: what a loop turns a ring by, when it keeps that ring to itself.
 4. turnOne: one ring turned, and the others left.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_CayleysTurnOfAMatrixAndTheSetOfTurnsThatLoopsMake
import Theorems.Thm_APFSib_the_common_knock_descends_to_the_readout_as_a_central_quarter_turn_every_closed_process_keeps_its_way_round_and_no_question_sees_a_common_turn
import Theorems.Thm_APFSib_to_any_fineness_the_loops_of_a_context_are_all_the_unitary_turns_of_its_rings_and_steps_as_small_as_wanted_join_them_to_doing_nothing

set_option autoImplicit false

namespace APFSib.K3OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun

variable {n : ℕ}

/-- One for an unmarked output, minus one for a marked. -/
def signOf (p : Outs n) (r : Fin n) : ℝ := if p (r, false) then -1 else 1

/-- The signed count of a family's first outputs at ring `r`: unmarked less marked. -/
def signedCount (r : Fin n) (P : List (Outs n)) : ℝ := (P.map fun p => signOf p r).sum

/-- The part of a ring's number that its first output shows. -/
def shown (z : ℂ) : ℝ := z.re - z.im

/-- What a loop turns ring `r` by, when it keeps ring `r` to itself. -/
def SectorTurn (r : Fin n) (z : ℂ) : Prop := ∃ L S, LoopNum (n := n) L S ∧ turnOf L S *ᵥ Pi.single r 1 = z • Pi.single r 1

/-- Ring `r` turned by `z`, and the others left. -/
def turnOne (r : Fin n) (z : ℂ) : Mt n := diagonal fun s => if s = r then z else 1

end APFSib.K3OnTheOccupant
