/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_TheTagsOfPathsWithOneMeetingWhoseReadingTellsItsBranchMapAfterTheHeldMapHavingARowWithEntriesOfTwoSizes
title: The tags of paths with one meeting whose reading tells: its branch map after the held map has a row with
 entries of two sizes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 08:11 Pacific: "Proceed", to this seat's line on the builder's kinds row and the
 undo's weight. Row 221's TryTag and Quiet.
status: DEFINITION.
statement: in words.
 1. (isTelling) A tag of a path with one meeting, holding the map G the helper had followed and the reading's
    branch map R, is telling when some row of R after G has two entries of different sizes. No other tag is.
note: Where the reading is quiet after G (row 221's Quiet), no branch of it gives a telling tag. The choice between
 telling and not is made with classical logic; nothing is computed with it. No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of
 their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheTrysPathsAsAListWithRepeatsBuiltByTheProgramsOwnStepsAndTheWeightAVectorHasOnThePathsOfOneKind

set_option autoImplicit false

open Matrix APFSib.OneTry

namespace APFSib.Telling

open Classical in
/-- 1. The tags of paths with one meeting whose reading tells. -/
noncomputable def isTelling : TryTag → Bool
  | .undo _ G R => decide (¬ ∀ a : Fin 2, ‖(R * G) a 1‖ = ‖(R * G) a 0‖)
  | _ => false

end APFSib.Telling
