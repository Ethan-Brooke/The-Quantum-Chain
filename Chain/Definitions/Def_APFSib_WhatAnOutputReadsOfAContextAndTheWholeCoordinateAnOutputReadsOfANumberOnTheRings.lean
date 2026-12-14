/-
APF Foundation Ledger — definition node (Sib, Closet research, 2026-12-12; not gated, not reviewed, not proposed for landing)
name: APFSib_WhatAnOutputReadsOfAContextAndTheWholeCoordinateAnOutputReadsOfANumberOnTheRings
title: What an output reads of a context, and the whole coordinate an output reads of a number on the rings
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-12 20:54 ("Yes, we are going to need that let's derive it now"), to Sib's
 question of 20:47 whether to type the step from "keeps K1's table" to "keeps the score". A direction, not a
 ruling. An output is a ring and one of its marks 3 and 7, as in row 917 (the master's K1OnRecords): mark 3 is
 `false`, mark 7 is `true`. Used: the master's CtxN (row 525).
status: DEFINITIONS. Two, both readings of master objects; nothing new is asserted.
statement: in words.
 1. (outRead) What an output reads of a context: mark 3 of its ring for `false`, mark 7 for `true`. These are the
    listed distinctions a hold rearranges, read on the occupant's rings.
 2. (numCoord) The whole coordinate an output reads of a number on the rings: the real part of its ring's number
    for mark 3, the imaginary part for mark 7. It is row 917's outCoord on whole numbers.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_AContextOfAnyNumberOfHeldRingsItsWaysAFamilyItsTallyAndItsNumberOneGaussianNumberForEachRing

set_option autoImplicit false

namespace APFSib.MobiusOccupant.HoldsOnFamilies

open APFOccupant.AnyRings

variable {n : ℕ}

/-- 1. What an output reads of a context: mark 3 of its ring for `false`, mark 7 for `true`. -/
def outRead (o : Fin n × Bool) (c : CtxN n) : Bool := if o.2 then (c o.1).2 7 else (c o.1).2 3

/-- 2. The whole coordinate an output reads of a number on the rings: the real part of its ring's number for
mark 3, the imaginary part for mark 7. -/
def numCoord (z : Fin n → GaussianInt) (o : Fin n × Bool) : ℤ := if o.2 then (z o.1).im else (z o.1).re

end APFSib.MobiusOccupant.HoldsOnFamilies
