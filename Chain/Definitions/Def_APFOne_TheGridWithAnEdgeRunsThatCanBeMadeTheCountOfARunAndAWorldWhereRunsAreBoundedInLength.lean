/-
APF Foundation Ledger — definition node (the builder, session EthanBrooke-01WrrBvu, 2026-12-14, pass 719; research, record 196)
name: APFOne_TheGridWithAnEdgeRunsThatCanBeMadeTheCountOfARunAndAWorldWhereRunsAreBoundedInLength
title: The grid with an edge: the count of a run, runs bounded in length, the records of a point, and a ring of
 places
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-14 09:27 Pacific: "YES", to this seat's offer of 09:26: type row 877
 with an edge, hops missing at some places, so that a world finite by a horizon (record 108's third way) is on the
 table formally. Row 877 is Sib's grid end without ruling A.
status: SUPPLIED definitions; nothing here is an input or a claim.
statement: in words.
 1. runCount w: the oriented count of a run of hops, up one along an axis for a hop forward and down one for a hop
    back (row 877's count, as a definition).
 2. Bounded N w: the run has at most N hops. A horizon by length: if each hop keeps a record (a tick then a
    making, rows 1569 and 1570) and the records a run can keep are bounded, the runs that can be made are bounded.
 3. countHop h p: a hop on points of the grid, one step along its axis.
 4. coordRecord: the records of a point: for each axis and whole number, whether the point has that coordinate.
 5. ringHop n h p, ringRecord: a ring of n places, a hop one place round, and the records of a place.
note: The reading in 2, that the records a run keeps bound its length, is this seat's, not ruled. Research row:
 not an installed count change (record 196). No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Pi.Basic

set_option autoImplicit false

namespace APFOne.GridWithAnEdge

/-- 1. The oriented count of a run of hops. -/
def runCount {d : ℕ} : List (Fin d × Bool) → Fin d → ℤ
  | [] => 0
  | h :: w => (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + runCount w

/-- 2. A run of at most `N` hops. -/
def Bounded {d : ℕ} (N : ℕ) (w : List (Fin d × Bool)) : Prop := w.length ≤ N

/-- 3. A hop on points of the grid: one step along its axis. -/
def countHop {d : ℕ} (h : Fin d × Bool) (p : Fin d → ℤ) : Fin d → ℤ :=
  (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + p

/-- 4. The records of a point: for each axis and whole number, whether the point has that coordinate. -/
def coordRecord {d : ℕ} (k : Fin d × ℤ) (p : Fin d → ℤ) : Bool := decide (p k.1 = k.2)

/-- 5. A hop on a ring of `n` places: one place round, forward or back. -/
def ringHop (n : ℕ) (h : Fin 1 × Bool) (p : ZMod n) : ZMod n := if h.2 = true then p + 1 else p - 1

/-- 5. The records of a place on the ring: whether it is the place named. -/
def ringRecord (n : ℕ) (k : ZMod n) (p : ZMod n) : Bool := decide (p = k)

end APFOne.GridWithAnEdge
