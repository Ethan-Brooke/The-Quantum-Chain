/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-30; not gated, not reviewed)
name: APFSib_ProcessTreesOfInstrumentsOnTheCornersOfAnyFiniteSetOfNumbersTheirLeavesTheMapAlongEachWhereEachEndsAndGrafts
title: Process trees of instruments on the corners of any finite set of numbers: their leaves, the map along each,
 where each ends, and grafts
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder's pass 305 (PTree, leafN, leafK) and this seat's Tree8, leafN8, leafK8, leafEnd8 and graft8
 (rows 181 and 182), carried from one number and from three to the corners of any finite set.
status: DEFINITIONS.
statement:
 1. InstM ι J: an instrument on the corners ι: its branches, a map of each, and the next situation of each.
 2. TreeM: a process tree of such instruments.
 3. leafNM, leafKM, leafEndM: a tree's leaves, the map along each (the first rightmost), and where each ends.
 4. graftM: a tree with a tree from each situation set at each of its ends.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false

namespace APFSib.MTree

/-- 1. An instrument on the corners `ι`: its branches, the map of each, and the next situation of each. -/
structure InstM (ι J : Type) : Type where
  n : ℕ
  K : Fin n → Matrix ι ι ℂ
  next : Fin n → J

/-- 2. A process tree of such instruments. -/
inductive TreeM {ι J : Type} (B : J → Type) (isem : ∀ s, B s → InstM ι J) : J → Type where
  | done (s : J) : TreeM B isem s
  | step (s : J) (b : B s) (child : (j : Fin (isem s b).n) → TreeM B isem ((isem s b).next j)) : TreeM B isem s

variable {ι J : Type} [Fintype ι] [DecidableEq ι] {B : J → Type} {isem : ∀ s, B s → InstM ι J}

/-- 3. The number of a tree's leaves. -/
def leafNM : {s : J} → TreeM B isem s → ℕ
  | _, .done _ => 1
  | _, .step _ _ child => ∑ j, leafNM (child j)

/-- 3. The map along each leaf, the first rightmost. -/
def leafKM : {s : J} → (t : TreeM B isem s) → Fin (leafNM t) → Matrix ι ι ℂ
  | _, .done _ => fun _ => 1
  | _, .step s b child => fun l =>
      leafKM (child ((finSigmaFinEquiv (n := fun j => leafNM (child j))).symm l).1)
        ((finSigmaFinEquiv (n := fun j => leafNM (child j))).symm l).2 *
      (isem s b).K ((finSigmaFinEquiv (n := fun j => leafNM (child j))).symm l).1

/-- 3. Where each leaf ends. -/
def leafEndM : {s : J} → (t : TreeM B isem s) → Fin (leafNM t) → J
  | _, .done s => fun _ => s
  | _, .step _ _ child => fun l =>
      leafEndM (child ((finSigmaFinEquiv (n := fun j => leafNM (child j))).symm l).1)
        ((finSigmaFinEquiv (n := fun j => leafNM (child j))).symm l).2

/-- 4. A tree with a tree from each situation set at each of its ends. -/
def graftM : {s : J} → TreeM B isem s → (∀ s', TreeM B isem s') → TreeM B isem s
  | _, .done s, k => k s
  | _, .step s b child, k => .step s b (fun j => graftM (child j) k)

end APFSib.MTree
