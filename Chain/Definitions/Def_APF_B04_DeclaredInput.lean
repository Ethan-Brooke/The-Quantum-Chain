/-
APF Foundation Ledger — input node
node_id: 8c2b43e8-cb86-4ce8-80f4-ad40027bbce7
name: APF_B04_DeclaredInput
title: Declared input — B04 — Finite capacity A1
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF Reconstruction Spine/FOUNDATION_INPUTS.json; revision 2026-10-04.1; SHA-256 bb3b59f6011dd70c5d34c9c830ab65aad0a224b11e26d4d438c4e1ab2ad445c4; declared input B04.
statement: Each physical context has finite available capacity, C_Gamma < infinity.
-/
import Mathlib.Data.Real.Basic

/-! B04, revision 2026-10-04.1: capacity at EACH original physical context.
Context ranges over the original source contexts; C is their original capacity,
not a selected subfamily or a bound on every nominal protocol bill.
Finite real typing expresses finiteness, and the predicate retains nonnegativity.
Source: Supplement v9.27:1763-1776,1851-1860,2650-2652.
This defines the adopted input, not a derived capacity theorem; the bound of
record foundation_capacity_bound_infimal is unchanged and is not reproved here.
-/
set_option autoImplicit false
namespace APFB04

def B04FiniteCapacity {Context : Type*} (C : Context → ℝ) : Prop :=
  ∀ g, 0 ≤ C g

end APFB04
