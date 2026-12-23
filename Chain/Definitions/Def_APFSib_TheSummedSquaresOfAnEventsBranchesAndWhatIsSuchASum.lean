/-
name: APFSib_TheSummedSquaresOfAnEventsBranchesAndWhatIsSuchASum
title: The summed squares of an event's branches, and what is such a sum
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the closing theorem on the rebuilt occupant, Closet d8a13b846, 22 December 2026, on the author's word to him of 15:37, "It's discharged what's next";
 research, carried under record 196. Definitions are placed apart from theorems, in layers. No statement is changed.
status: definitions only.
statement: in words.
 squares: the squares of an event's branches, summed. Squared: a matrix is, four times over, such a sum. heft: how much a Gaussian whole number holds.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFSib_OneEventAfterAnother
import Theorems.Thm_APFSib_K5_on_the_rebuilt_occupant_its_four_clauses_together_for_every_event_of_the_fragment_on_a_member_beside_a_reference_of_the_occupants_own_rings

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

variable {n : ℕ}

/-- The squares of an event's branches, summed. -/
noncomputable def squares (X : Event n) : Matrix (Fin n) (Fin n) ℂ := (X.map fun S => (runNum S)ᴴ * runNum S).sum

/-- `A` is, four times over, the summed squares of some event's branches. -/
def Squared (A : Matrix (Fin n) (Fin n) ℂ) : Prop := ∃ X : Event n, squares X = (4 : ℂ) • A

/-- How much an entry weighs on the diagonal: the sizes of its two whole parts, added. -/
def heft (z : GaussianInt) : ℕ := z.re.natAbs + z.im.natAbs

end APFSib.ClosingOnTheOccupant
