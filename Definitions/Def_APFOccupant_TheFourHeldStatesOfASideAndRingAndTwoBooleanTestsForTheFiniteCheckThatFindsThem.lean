/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-09; not gated, not reviewed)
name: APFOccupant_TheFourHeldStatesOfASideAndRingAndTwoBooleanTestsForTheFiniteCheckThatFindsThem
title: The four held states of a side and ring, and two Boolean tests for the finite check that finds them
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Sib's side pass 6 (2b20327c…2f5d), carried into the master tree with credit: the definitions
 of her file, line for line, split out so that her theorems stand in a file with no definition (row 527). The author
 to the builder, 2026-12-09 10:28 Pacific: "I rule yes on all three" (record 140). Imported: the side and ring (K1).
status: SUPPLIED definitions, for a finite check. Nothing here is an input.
statement: in words.
 1. (H1, H2, H3, H4) Four states of a side and ring of eight marks: two on each side.
 2. (all8) A Boolean test for an equation at all eight marks.
 3. (same) A Boolean test for one state being another.
 4. (anyAgree) At a mark, whether some two of the four states agree there.
note: Row 527 proves these four are exactly the held states. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Definitions.Def_APFPaper5_K1_PutBackUpToAChangeThePerturbationsCannotSee
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false

namespace APFOccupant.HeldRing

open LawsOfForm APFPaper5.K1.SideAndRing

/-- The four held states, as the finite check finds them. -/
def H1 : St := (false, ![true, false, false, true, false, false, true, false])
def H2 : St := (false, ![false, false, true, false, true, false, false, true])
def H3 : St := (true, ![false, false, true, false, false, true, true, false])
def H4 : St := (true, ![false, true, false, true, false, false, false, true])

/-- A Boolean test for an equation at all eight marks. -/
def all8 (f g : Fin 8 → Bool) : Bool :=
  (f 0 == g 0) && (f 1 == g 1) && (f 2 == g 2) && (f 3 == g 3) && (f 4 == g 4) && (f 5 == g 5) && (f 6 == g 6) &&
    (f 7 == g 7)

/-- A Boolean test for one state being another. -/
def same (z z' : St) : Bool := (z.1 == z'.1) && all8 z.2 z'.2

/-- At each mark, some two of the four held states agree. -/
def anyAgree (i : Fin 8) : Bool :=
  (H1.2 i == H2.2 i) || (H1.2 i == H3.2 i) || (H1.2 i == H4.2 i) || (H2.2 i == H3.2 i) || (H2.2 i == H4.2 i) ||
    (H3.2 i == H4.2 i)

end APFOccupant.HeldRing
