/-
name: APFAuditor_SquaredSizesOfTwoReadingsBesideAFixedReference
title: Squared sizes of two readings beside a fixed reference
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 262 and 263, Closet branches auditor/262-e18ec1de and auditor/263-d26e65bc, 21 December 2026; private
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. weight: a squared size. ref: the reference 1 + 3i. score: the squared size beside the reference. table: four values.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFAuditor_TheProductAndTheRelativeReadingOfTwoSettledRingsByTheirMarks

set_option autoImplicit false

namespace Auditor263

open Auditor259 Auditor262

open APFPaper5.K1.SideAndRing (knock held)

def u : M := (false,false)

def v : M := (true,false)

def weight (z : G) : ℤ := z.re^2 + z.im^2

def ref : G := ⟨1,3⟩

def score (z : G) : ℤ := weight (ref + z)

def table {α : Type} (f : M → M → α) := [f u u, f u v, f v u, f v v]

end Auditor263
