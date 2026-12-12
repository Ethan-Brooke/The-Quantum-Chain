/-
APF Foundation Ledger — definition node (Sib, atom pass 6, 2026-12-11; not gated, not reviewed)
name: APFSib_AFamilyOfContextsAtAPointWithNoMemberRepeatedItsDrawingAndItsDrawingWithEveryMemberKnocked
title: A family of contexts at a point with no member repeated, its drawing, and its drawing with every member knocked
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-11 15:20 ("1,2b,3b"), choosing call 2 (b) of Sib's TEE-UP of 15:20: restate the
 four ends that reach call 24 (a place may hold a context more than once) on families with no repeated member, so
 that call 24 is not reached. Record 107: a place is the family of contexts at a point. Built on the master's
 context of any number of held rings (CtxN, WayN, waysN, knockCtx).
status: SUPPLIED definitions. Nothing here is an input.
statement: in words.
 1. (SetFamily) A family of contexts at a point in which no context appears twice: a finite set of contexts.
 2. (setDrawing) The drawing of its ways: for each way, how often it is drawn among the members.
 3. (setDrawingKnocked) The drawing of the same family with every member knocked.
note: This is record 107's family read without multiplicity, as the author chose. It does not say a place cannot hold
 a context twice; it says nothing about such a place. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Definitions.Def_APFOccupant_AContextOfAnyNumberOfHeldRingsItsWaysAFamilyItsTallyAndItsNumberOneGaussianNumberForEachRing

set_option autoImplicit false

namespace APFSib.NoRepeats

open APFOccupant.AnyRings

variable {n : ℕ}

/-- 1. A family of contexts at a point in which no context appears twice. -/
abbrev SetFamily (n : ℕ) : Type := Finset (CtxN n)

/-- 2. The drawing of the family's ways: for each way, how often it is drawn among the members. -/
def setDrawing (F : SetFamily n) : WayN n → ℤ := ∑ c ∈ F, waysN c

/-- 3. The drawing of the same family with every member knocked. -/
def setDrawingKnocked (F : SetFamily n) : WayN n → ℤ := ∑ c ∈ F, waysN (knockCtx c)

end APFSib.NoRepeats
