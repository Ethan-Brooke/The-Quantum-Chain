/-
name: APFSib_TheOnesWayCrossingTheOthersMarkAtEachMomentOfItsReEntry
title: The one's way crossing the other's mark at each moment of its re-entry
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet acab7f48d, e398d79ef and 6f220effb (MSG Sib 651 to 653), 21 December 2026; research, carried under
 record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. at_, stepped: a context, and a family, knocked n times.
 2. crossing: what crossed the first's one mark at moment n, a drawn side turning it over. The second steps u for each
    step of the first, and what has crossed steps v.
 3. round: the four moments of the first's re-entry, side by side.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFAuditor_AHeldFamilyMadeFromTheTwoMarksOfOneHeldRing

set_option autoImplicit false

namespace APFSib.OwnStep

open APFOccupant.AnyRings APFPaper5.K1.SideAndRing Auditor259 Auditor262 APFOne.TheFamilyOnTheRing

/-- The first occupant at its moment `n`. -/
def at_ (n : ℕ) (c : CtxN 1) : CtxN 1 := knockCtx^[n] c

/-- A family stepped `n` times. -/
def stepped (n : ℕ) (s : FamilyN 1) : FamilyN 1 := advance^[n] s

/-- What crossed at moment `n`, seen at moment 3: the second had stepped `u * n` times when it crossed, the first's mark turned it
over or not, and it has stepped `v` for each step of the first since. -/
def crossing (u v : ℕ) (c : CtxN 1) (s : FamilyN 1) (n : ℕ) : FamilyN 1 :=
  arm ((at_ n c 0).2 3) (stepped (u * n + v * (3 - n)) s)

/-- The four moments of one round, side by side. -/
def round (u v : ℕ) (c : CtxN 1) (s : FamilyN 1) : FamilyN 1 :=
  crossing u v c s 0 ++ (crossing u v c s 1 ++ (crossing u v c s 2 ++ crossing u v c s 3))

end APFSib.OwnStep
