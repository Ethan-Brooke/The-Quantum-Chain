/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-09; not gated, not reviewed)
name: APFOccupant_SidePass16sMovesAsPaper1FragmentsAtOneBoundaryAWordAsItsListFirstMoveFirstAndTheRecordsItLeaves
title: Side pass 16's moves as Paper 1 fragments at one boundary; a Paper 1 word as side pass 16's list (first move
 first); and the records a word leaves
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-09 21:47 Pacific: "Proceed". MSG sib 295 asks this seat to join
 side pass 16 to Def_APFPaper5_K2_ClosedBoundary with the records readout, as rows 567 and 568 did for the number.
 Under record 153 (the K2 readout follows Paper 5's route: readout equivalence by records). Imported: K2's readout
 equivalence (master, unchanged) and side pass 16 (carried beside this row).
status: SUPPLIED definition. Nothing here is an input.
statement: RFrag n: one boundary (Unit), whose fragments are side pass 16's moves (a one-ring knock; an exchange of
 rings). toList: a Paper 1 word as a list whose head is done last (Paper 1 runs the first fragment first). ofList: a
 list as a Paper 1 word. recordsLeft: the record profile a word leaves at a number in, the phase-blind records its
 number out satisfies (record 153). definedAlways: every word is defined.
note: "Every word defined" is total evaluation of these maps, as Auditor 032 read row 568's; it is not the original
 B06 continuation domain.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper5_K2_ClosedBoundary
import Definitions.Def_APFOccupant_UnderPaper5sRouteTheNumberAsAGaussianModuleTheRingMovesAsLinearMapsARunsActionWalkingBackAPhaseBlindRecordAndReadoutEquivalenceByRecords

set_option autoImplicit false

namespace APFOccupant.RecordsAtK2

open APFOccupant.Records

variable {n : ℕ}

/-- Side pass 16's moves as Paper 1 fragments at one boundary. -/
abbrev RFrag (n : ℕ) : Unit → Unit → Type := fun _ _ => Move n

/-- A Paper 1 word as side pass 16's list: Paper 1 runs the first fragment first, the list runs its head last. -/
def toList : {a b : Unit} → APFPaper1.Continuation.Word (RFrag n) a b → List (Move n)
  | _, _, .nil _ => []
  | _, _, .cons f w => toList w ++ [f]

/-- A list as a Paper 1 word. -/
def ofList : List (Move n) → APFPaper1.Continuation.Word (RFrag n) () ()
  | [] => .nil ()
  | m :: l => (ofList l).append (.cons m (.nil ()))

/-- The record profile a word leaves: the phase-blind records its number satisfies (record 153). -/
def recordsLeft (_g : Unit) (w : APFPaper1.Continuation.WordFrom (RFrag n) _g) (x : X n) : (X n → Prop) → Prop :=
  fun r => PhaseRecord r ∧ r (act (toList w.2) x)

/-- Every word is defined. -/
def definedAlways (_g : Unit) (_x : X n) (_w : APFPaper1.Continuation.WordFrom (RFrag n) _g) : Prop := True

end APFOccupant.RecordsAtK2
