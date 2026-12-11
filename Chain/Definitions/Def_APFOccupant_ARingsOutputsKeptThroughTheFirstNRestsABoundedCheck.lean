/-
APF Foundation Ledger — definition node DRAFT (Sib, side pass 9, 2026-12-09; carried into the master tree by the builder, 2026-12-09 14:35; not gated, not reviewed)
name: APFOccupant_ARingsOutputsKeptThroughTheFirstNRestsABoundedCheck
title: A ring's outputs kept through the first N rests: a bounded check
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Sib's side pass 9 (MSG 282), package sha256
 1e315b9dd45b4fe0d71adaf76b6cf5924a08e5ba2bcc134e5a9f44aca9e0e3bc, file sha256 93ef317353bd9b1ab47afb8f5d92f94997966ee3f3426a54bd26891f54150ad0: her one definition and its
 decidability instance, moved here from her theorem file so that the master's theorem file holds no definition;
 the builder carried it into the master tree on the author's word to this seat, 2026-12-09 14:30 Pacific ("Confirmed proceed", confirming the rulings Sib relays in MSG 282 and 284, and her ask to carry side passes 8 and 9). The code below this header is hers, unchanged but for import paths moved from the candidate tree to the master.
status: SUPPLIED definition. Nothing here is an input.
statement: keepsOutputsTo N a s: marks 3 and 7 of s stay as they are through the first N rests at input a.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper5_K1_PutBackUpToAChangeThePerturbationsCannotSee
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
set_option autoImplicit false
namespace APFOccupant.Rest
open APFPaper5.K1.SideAndRing

/-- The outputs, marks 3 and 7, stay as they are through the first `N` rests. -/
def keepsOutputsTo (N : ℕ) (a : Bool) (s : Fin 8 → Bool) : Prop :=
  ∀ n ≤ N, LawsOfForm.settle LawsOfForm.eightStep a n s 3 = s 3 ∧ LawsOfForm.settle LawsOfForm.eightStep a n s 7 = s 7

instance (N : ℕ) (a : Bool) (s : Fin 8 → Bool) : Decidable (keepsOutputsTo N a s) := by
  unfold keepsOutputsTo; infer_instance

end APFOccupant.Rest
