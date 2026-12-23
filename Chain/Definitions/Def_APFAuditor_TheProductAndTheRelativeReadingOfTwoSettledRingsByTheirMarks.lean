/-
name: APFAuditor_TheProductAndTheRelativeReadingOfTwoSettledRingsByTheirMarks
title: The product and the relative reading of two settled rings, by their marks
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 262 and 263, Closet branches auditor/262-e18ec1de and auditor/263-d26e65bc, 21 December 2026; private
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. turn: a knock on a pair of marks. phi: the number of a pair of marks. rel: K1's reading of one ring against the other.
 2. rawJoint, relJoint: the product, and the relative reading set to agree at 00. differs: whether cells 3 and 7 differ.
 3. box: a mixed difference of four values.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBuilder_K1OnHeldRingsHoldsThatKeepATableWithSignsTheRecordsAnOutputNeedsAndAnOutputReadAgainstOneMoreRing
import Definitions.Def_APFAuditor_HeldFamiliesOfAnyWholeNumberAndTheMirroredFamilyKnockedOnce

set_option autoImplicit false

namespace Auditor262

open Auditor259 APFOccupant.AnyRings APFPaper5.K1.SideAndRing

open APFBuilder.K1OnHeldRings (against)

open APFOne.TheFamilyOnTheRing

abbrev M := Bool × Bool

def turn (p : M) : M := (!p.2,p.1)

def phi (p : M) := sign p.1 + sign p.2 * quarter

def rel (p q : M) := against p.1 p.2 q.1 q.2

def differs (p : M) := xor p.1 p.2

def rawJoint (p q : M) := phi p * phi q

def relJoint (p q : M) := seed * phi (rel p q)

/-- Any number of terms depending on just one reading at a time
    and any number of terms invariant under a joint knock still
    leave the same mixed difference. A nonlinear combination is outside. -/
def box (F : M → M → G) (p q : M) :=
  F p p + F q q - F p q - F q p

end Auditor262
