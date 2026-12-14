/-
APF Foundation Ledger — definition node (Sib, Closet research, 2026-12-13; not gated, not reviewed, not proposed for landing)
name: APFSib_EveryMarkHasItsTwinTwoKnocksOnAndTheSearchWithTheWaysClosedTwoKnocksOn
title: Every mark has its twin two knocks on; and the search with the ways closed two knocks on
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences are read from FOUNDATION_INPUTS 2026-12-13.1; none is used here.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 17:04 Pacific, "keep pushing" (a direction; not a ruling), after MSG sib 460.
 Found by this seat's search (C, on the author's computer) as the weakest of the conditions tried that still
 forces eight: weaker than the half turn S and than the counts two knocks on.
status: SUPPLIED definitions, of this seat's. What is claimed of them is proved in the theorem files.
statement: in words.
 1. EveryMarkHasItsTwinTwoKnocksOn: for every mark some mark reads, at each held state, what the first read two
    knocks earlier. A mark's twin may be the mark itself (a mark that reads the same two knocks on).
 2. twinsOk: every way in a list has its way two knocks on in the list.
 3. searchTwins n: the search of the sibling definition file with twinsOk in place of countsOk.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheSearchOfEveryNetworkOfMarksByTheWaysItsMarksReadAndItsKnocksOneMarkAtATime

set_option autoImplicit false

namespace APFSib.EightMarks

/-- 1. Every mark has its twin two knocks on. -/
def EveryMarkHasItsTwinTwoKnocksOn {n : ℕ} (h : Fin 4 → Fin n → Bool) : Prop :=
  ∀ i, ∃ j, ∀ c, h c j = h (c + 2) i

/-- 2. Every way in the list has its way two knocks on in the list. -/
def twinsOk (L : List ℕ) : Bool := L.all fun P => L.contains (rot2 P)

/-- 3. The search with the ways closed two knocks on. -/
def searchTwins (n : ℕ) : Bool :=
  (sortedLists (n - 4) 0).any fun rest =>
    twinsOk (withTheFour rest) &&
      (feasible n (heldPts fun c => stateOf (withTheFour rest) (c % 4)) &&
        dfs n (fun c => stateOf (withTheFour rest) (c % 4)) (4 * 2 ^ n + 4) 0
          (stateOf (withTheFour rest) 0) [stateOf (withTheFour rest) 0]
          (heldPts fun c => stateOf (withTheFour rest) (c % 4)))

end APFSib.EightMarks
