/-
name: APFBuilder_ThreeReadingsOfTwoOccupantsChangedOver
title: Three readings of two occupants changed over
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, Closet builder/596 to 598, 21 December 2026; research, carried under record 196. Definitions are
 placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. Held, Table: a number on each ring; a number for each ring of the first and each ring of the second.
 2. turn, renamed, mirror: every number turned; ring names changed over; every number read the other way round.
 3. same, opposite, joined, doubled: the pairing the same way round; the opposite; a sum with its change-over, of either
    sign; and Seeker 339's joint of two rings, the opposite pairing beside its mirror.
note: Tables only. No tally, occupant or place is used.
No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false

namespace Builder.WhichIsWhich597

/-- What an occupant of `n` rings holds: one number on each ring. -/
abbrev Held (n : ℕ) := Fin n → GaussianInt

/-- One number for each ring of the first and each ring of the second. -/
abbrev Table (n : ℕ) := Fin n → Fin n → GaussianInt

/-- The quarter turn. -/
def iG : GaussianInt := ⟨0, 1⟩

/-- A turn of an occupant: every number it holds is turned. -/
def turn {n : ℕ} (a : Held n) : Held n := fun k => iG * a k

/-- The ring names changed over, and nothing else. -/
def renamed {n : ℕ} (M : Table n) : Table n := fun k j => M j k

/-- Every number read the other way round. -/
def mirror {n : ℕ} (M : Table n) : Table n := fun k j => star (M k j)

/-- The pairing the same way round. -/
def same {n : ℕ} (a b : Held n) : Table n := fun k j => a k * b j

/-- The pairing the opposite way round. -/
def opposite {n : ℕ} (a b : Held n) : Table n := fun k j => a k * star (b j)

variable {n : ℕ}

/-- Both signs can be met, so the strong reading leaves the sign open. -/
def joined (e : GaussianInt) (a b : Held n) : Table n := fun k j => a k * b j + e * (b k * a j)

/-- Seeker 339's kind of joint, on one ring each: the opposite pairing and its mirror, on two rings of the joint. -/
def doubled (a b : GaussianInt) : Fin 2 → GaussianInt := ![a * star b, b * star a]

end Builder.WhichIsWhich597
