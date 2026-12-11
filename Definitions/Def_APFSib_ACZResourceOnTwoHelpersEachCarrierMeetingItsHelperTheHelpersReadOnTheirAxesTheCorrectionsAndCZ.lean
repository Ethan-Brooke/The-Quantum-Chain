/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-30; not gated, not reviewed)
name: APFSib_ACZResourceOnTwoHelpersEachCarrierMeetingItsHelperTheHelpersReadOnTheirAxesTheCorrectionsAndCZ
title: A CZ resource on two helpers: each carrier meeting its helper, the helpers read on their axes, the corrections,
 and CZ
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-30 09:53 Pacific: "if you think about your problem for a bit it will disolve", and 09:58:
 "yes, proceed", to this seat's reading. The carriers never travel or take a turn of the H kind during a two-carrier
 gate; the moving falls on fresh helpers, whose failures cost nothing and are retried. The ruling of 2026-11-30 08:00
 (RULING of 08:01): ways of different pairs that meet make the mark of the pair. This seat's meeting identities
 (row 180) and the world's x-reading, exact on its axis Py(±v) (`xread_reading_shape`).
status: DEFINITIONS. Matrices on four numbers, the two carriers (c, t) and two helpers (a, b), in that order.
statement:
 1. W4: the corners of four numbers, the carriers' sides then the helpers'.
 2. rowAxis m v: the row that reads a number on the axis Py(v), side m true, or Py(−v), side m false.
 3. readHelpers: the helpers read, a on its axis and b on its, the carriers left as they were.
 4. meetPairs s1 s2: the mark of the pair made by the meeting of c with a, record s1, and of t with b, record s2.
 5. flatRes h1 h2: the resource one half times h1(a) h2(b) times minus one where both helpers are at their second
    sides.
 6. resIn R: the carriers' corners taken into the four numbers', the helpers holding R.
 7. czM: CZ on the two carriers, minus one where both are at their second sides.
 8. corrC, corrT: the diagonal each carrier is left with on an outcome.
 9. prepRes r: the resource two fresh helpers at both sides leave after they meet, record r, and b takes the
    unscaled H turn: flatRes with h1 one and h2 the sign at b's second side where r is the second record.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFTarget_TheFarEndPaper5sSoundFragmentAndItsFourSaturationConditionsAsNamedFurtherKs
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false

open Matrix

namespace APFSib.CZResource

/-- 1. The corners of four numbers: the two carriers' sides, then the two helpers'. -/
abbrev W4 : Type := (Fin 2 × Fin 2) × (Fin 2 × Fin 2)

/-- 2. The row that reads a number on the axis Py(v) (side `m` true) or Py(−v) (side `m` false). -/
noncomputable def rowAxis (m : Bool) (v : ℂ) (a : Fin 2) : ℂ :=
  (if a = 0 then 1 else if m then v else -v) / ((Real.sqrt 2 : ℝ) : ℂ)

/-- 3. The helpers read, each on its axis, the carriers left as they were. -/
noncomputable def readHelpers (m1 : Bool) (v1 : ℂ) (m2 : Bool) (v2 : ℂ) : Matrix (Fin 2 × Fin 2) W4 ℂ :=
  Matrix.of fun y w => if w.1 = y then rowAxis m1 v1 w.2.1 * rowAxis m2 v2 w.2.2 else 0

/-- 4. The meetings of c with a (record `s1`) and of t with b (record `s2`). -/
noncomputable def meetPairs (s1 s2 : Bool) : Matrix W4 W4 ℂ :=
  Matrix.diagonal fun w =>
    (if decide (w.1.1 = w.2.1) = s1 then 1 else 0) * (if decide (w.1.2 = w.2.2) = s2 then 1 else 0)

/-- 5. A flat resource: one half times `h1 a` times `h2 b`, times minus one where both helpers are at their second
sides. -/
noncomputable def flatRes (h1 h2 : Fin 2 → ℂ) (ab : Fin 2 × Fin 2) : ℂ :=
  (1 / 2) * h1 ab.1 * h2 ab.2 * (if ab.1 = 1 ∧ ab.2 = 1 then -1 else 1)

/-- 6. The carriers' corners taken into the four numbers', the helpers holding `R`. -/
def resIn (R : Fin 2 × Fin 2 → ℂ) : Matrix W4 (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun w y => if w.1 = y then R w.2 else 0

/-- 7. CZ on the two carriers. -/
def czM : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.diagonal fun y => if y.1 = 1 ∧ y.2 = 1 then -1 else 1

/-- 8. The side of a helper that meets its carrier at side `x` with record `s`. -/
def met (s : Bool) (x : Fin 2) : Fin 2 := if s then x else if x = 0 then 1 else 0

/-- 8. The diagonal the first carrier is left with. -/
def corrC (s1 s2 m1 : Bool) (v1 : ℂ) (h1 : Fin 2 → ℂ) (x : Fin 2) : ℂ :=
  (if met s1 x = 0 then 1 else if m1 then v1 else -v1) * h1 (met s1 x) *
    (if x = 1 ∧ s2 = false then -1 else 1) * (if s1 = false ∧ s2 = false then -1 else 1)

/-- 8. The diagonal the second carrier is left with. -/
def corrT (s1 s2 m2 : Bool) (v2 : ℂ) (h2 : Fin 2 → ℂ) (y : Fin 2) : ℂ :=
  (if met s2 y = 0 then 1 else if m2 then v2 else -v2) * h2 (met s2 y) * (if y = 1 ∧ s1 = false then -1 else 1)

/-- 9. The resource two fresh helpers at both sides leave after they meet, record `r`, and b takes the unscaled H
turn. -/
noncomputable def prepRes (r : Bool) : Fin 2 × Fin 2 → ℂ :=
  flatRes (fun _ => 1) (fun b => if r then 1 else if b = 1 then -1 else 1)

end APFSib.CZResource
