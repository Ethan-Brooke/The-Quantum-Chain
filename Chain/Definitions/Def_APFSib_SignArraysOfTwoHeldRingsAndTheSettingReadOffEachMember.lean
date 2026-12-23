/-
APF Foundation Ledger — private research, Sib
name: APFSib_SignArraysOfTwoHeldRingsAndTheSettingReadOffEachMember
title: Sign arrays of two held rings, and the setting read off each member
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author's word (20 Dec 19:21): "Just derive it silly", on the source search for Seeker 327's question
 (is there an obligation that the returned answer alone carry the partner's idle and ordinary knock behaviour,
 with no separate clock or setting input?). Seeker 327 (Closet 9d5083c): held sign pairs numbered 0 to 3 in
 order of the knock from (+,+); the raw joint is the outer array of the two sign vectors.
status: definitions only.
statement: Supplied definitions.
 1. knockSign s: the quarter turn of a sign pair, (x, y) to (-y, x).
 2. sv p: the held sign pair numbered p, from (+,+) in order of that knock.
 3. signArr p r: the raw sign array of two held rings, entry (i, j) the product of the first's sign i and the
    second's sign j.
 4. par p: the product of the two signs of pair p, plus one at rest and turned over by each knock.
 5. firstRead A: the product of the array's two entries in its first column.
 6. secondRead A: the product of the array's two entries in its first row.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace APFSib.SettingOffTheArray

/-- 1. The quarter turn of a sign pair, (x, y) to (-y, x). -/
def knockSign (s : Fin 2 → ℤ) : Fin 2 → ℤ := ![-(s 1), s 0]

/-- 2. The held sign pair numbered p, from (+,+) in order of the knock. -/
def sv : Fin 4 → Fin 2 → ℤ := ![![1, 1], ![-1, 1], ![-1, -1], ![1, -1]]

/-- 3. The raw sign array of two held rings. -/
def signArr (p r : Fin 4) : Fin 2 → Fin 2 → ℤ := fun i j => sv p i * sv r j

/-- 4. The product of the two signs of pair p. -/
def par (p : Fin 4) : ℤ := sv p 0 * sv p 1

/-- 5. The product of the array's two entries in its first column. -/
def firstRead (A : Fin 2 → Fin 2 → ℤ) : ℤ := A 0 0 * A 1 0

/-- 6. The product of the array's two entries in its first row. -/
def secondRead (A : Fin 2 → Fin 2 → ℤ) : ℤ := A 0 0 * A 0 1

end APFSib.SettingOffTheArray
