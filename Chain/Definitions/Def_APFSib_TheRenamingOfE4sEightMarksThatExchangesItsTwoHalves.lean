/-
APF Foundation Ledger — definition node (Sib, Closet research, 2026-12-12; not gated, not reviewed, not proposed for landing)
name: APFSib_TheRenamingOfE4sEightMarksThatExchangesItsTwoHalves
title: The renaming of E4's eight marks (the archive's eightStep) that exchanges its two halves: marks 0 and 4,
 1 and 5, 2 and 3, 6 and 7
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab; none is used here.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-12 17:11 Pacific, "Yes" (a direction; not a ruling). Found by this folder's
 search (search/iso_check.py, search/half_turn_symmetry_search.py) as the one renaming of E4's marks other than
 none that keeps its wiring.
status: SUPPLIED definition, of this seat's. What is claimed of it is proved in the theorem file.
statement: in words.
 1. halfTurnRenaming: the renaming that exchanges marks 0 and 4, 1 and 5, 2 and 3, and 6 and 7.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_LawsOfForm_Modulator
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false

namespace APFSib.TwoModulators

/-- 1. The renaming of E4's marks that exchanges its two halves. -/
def halfTurnRenaming : Fin 8 → Fin 8 := ![4, 5, 3, 2, 0, 1, 7, 6]

end APFSib.TwoModulators
