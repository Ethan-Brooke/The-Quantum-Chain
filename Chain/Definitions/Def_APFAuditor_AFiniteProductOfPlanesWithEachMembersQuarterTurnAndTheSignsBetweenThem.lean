/-
name: APFAuditor_AFiniteProductOfPlanesWithEachMembersQuarterTurnAndTheSignsBetweenThem
title: A finite product of planes, with each member's quarter turn and the signs between them
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 241, 21 December 2026, Closet auditor/241, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Member, Space, Signs: the members, the product in coordinates against one of them, and a sign for each two. J: a member's quarter turn. signed, sector, occupied: the vectors on which two turns differ by the sign, and whether there are
 any. bit, pattern, vector: the signs of one yes or no for each, and the vector that has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false

noncomputable section

namespace Auditor.Sectors241

open Complex

variable {k : ℕ}

abbrev Member (k : ℕ) := Option (Fin k)

abbrev Space (k : ℕ) := Finset (Fin k) → ℂ

abbrev Signs (k : ℕ) := Member k → Member k → Bool

def J (a : Member k) (v : Space k) (s : Finset (Fin k)) : ℂ :=
  match a with
  | none => I * v s
  | some j => if j ∈ s then v (s.erase j) else -v (insert j s)

def bit (t : Fin k → Bool) (a : Member k) := a.elim false t

def pattern (t : Fin k → Bool) : Signs k := fun a b => xor (bit t a) (bit t b)

def signed (b : Bool) (z : ℂ) : ℂ := if b then -z else z

def sector (e : Signs k) (v : Space k) :=
  ∀ a b s, J a v s = signed (e a b) (J b v s)

def occupied (e : Signs k) := ∃ v, v ≠ 0 ∧ sector e v

def vector (t : Fin k → Bool) (z : ℂ) : Space k :=
  fun s => (∏ j ∈ s, -(signed (t j) I)) * z

end Auditor.Sectors241
