/-
APF Foundation Ledger — private research, Sib
name: APFSib_TheRawArrayOfTwoGaussianMembersItsDoubleTurnAndItsProductAndConjugateReadings
title: The raw array of two Gaussian members, its double turn, and its product and conjugate readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author's word (20 Dec 13:34): "Check msgs then push ahead". Seeker 317 (Closet 1aaf02d, "When the two raw
 copies meet"): on one raw block the receiver reads both A + T(A) and A - T(A); the product reading zw kills the first
 and the conjugate reading z conj(w) the second; next test for P10, find a required downstream operation that makes one
 live array invisible. Record 235 (way C). Sib 612's R2.
status: definitions only.
statement: Supplied definitions.
 1. Raw: a raw array of four real entries, indexed by the real and imaginary parts of the two members.
 2. raw z w: the raw array of two members' numbers, entry (j, l) the j-th part of z times the l-th part of w.
 3. dbl A: the double turn on raw arrays, [[A11, -A10], [-A01, A00]].
 4. prodRead A and conjRead A: the product reading (A00 - A11) + i (A01 + A10) and the conjugate reading
    (A00 + A11) + i (A10 - A01).
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false

namespace APFSib.RawSheets

/-- 1. A raw array of four real entries. -/
abbrev Raw : Type := Fin 2 → Fin 2 → ℝ

/-- 2. The raw array of two members' numbers. -/
noncomputable def raw (z w : ℂ) : Raw := fun j l => (![z.re, z.im] j) * (![w.re, w.im] l)

/-- 3. The double turn on raw arrays. -/
def dbl (A : Raw) : Raw := ![![A 1 1, -(A 1 0)], ![-(A 0 1), A 0 0]]

/-- 4. The product reading. -/
def prodRead (A : Raw) : ℂ := ⟨A 0 0 - A 1 1, A 0 1 + A 1 0⟩

/-- 4. The conjugate reading. -/
def conjRead (A : Raw) : ℂ := ⟨A 0 0 + A 1 1, A 1 0 - A 0 1⟩

end APFSib.RawSheets
