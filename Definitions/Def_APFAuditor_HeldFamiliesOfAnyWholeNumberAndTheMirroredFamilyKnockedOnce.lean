/-
name: APFAuditor_HeldFamiliesOfAnyWholeNumberAndTheMirroredFamilyKnockedOnce
title: Held families of any whole number, and the mirrored family knocked once
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 262 and 263, Closet branches auditor/262-e18ec1de and auditor/263-d26e65bc, 21 December 2026; private
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. copies, times: a held family taken a whole number of times, two knocks for the reverse.
 2. image: a held family whose number is a given number times that of a ring at 00.
 3. alternative: the mirrored family of the two marks, knocked once.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFAuditor_AHeldFamilyMadeFromTheTwoMarksOfOneHeldRing
import Definitions.Def_APFAuditor_FourReadingsThroughOneLinkOfUnequalAmounts

set_option autoImplicit false

namespace Auditor262

open Auditor259 APFOccupant.AnyRings

def copies (s : FamilyN 1) : ℕ → FamilyN 1
  | 0 => []
  | n+1 => s ++ copies s n

def times (s : FamilyN 1) : ℤ → FamilyN 1
  | .ofNat n => copies s n
  | .negSucc n => arm true (copies s (n+1))

def image (z : G) := times A z.re ++ times D z.im

def alternative (t s : FamilyN 1) := advance (family true t s)

end Auditor262
