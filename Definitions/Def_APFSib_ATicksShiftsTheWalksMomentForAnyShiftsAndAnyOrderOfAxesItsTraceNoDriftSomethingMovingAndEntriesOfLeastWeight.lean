/-
APF Foundation Ledger — definition node (Sib, 2026-12-16; research, record 196)
name: APFSib_ATicksShiftsTheWalksMomentForAnyShiftsAndAnyOrderOfAxesItsTraceNoDriftSomethingMovingAndEntriesOfLeastWeight
title: A tick's shifts, the walk's moment for any shifts and any order of the axes, its trace, no drift, something
 moving, and entries of least weight
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to this seat, 2026-12-16 07:44 Pacific: "Keep pushing, let's close the rest of this", after Sib 520.
status: DEFINITIONS; research, record 196.
statement: (1) shiftOf: a shift along the axis by code (-1, 0, +1). (2) sideAt: which output a move takes at an
 axis's tick. (3) momentS: the walk's moment along an axis when the tick's first output moves s1 along it and the
 second s2: pass 756's moves (row 1645's moveM) summed, each weighed by how far it goes along that axis. The grid's
 tick is s1 = +1, s2 = -1 (the part with the axis from the place behind). (4) mtrace: a coin's trace. (5) NoDrift:
 every axis's moment has trace nought; for a coin whose cube is a multiple of one, the trace is the motion common to
 every two-part number, so this says no direction is carried over its opposite. (6) Moves: some axis's moment is
 not nought. (7) moveOrd, momentOrd: the moves and moments with the ticks along axes a, then b, then c (row 1645's
 are a, b, c = 1, 2, 0). (8) LeastEntries: every entry of the coin is not nought and has the least weight a
 Gaussian integer not nought can have, one: each part reaches each output, at least weight.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_ACoinAsAComplexMatrixRoundsAtRestSettlingToALimitThatLosesNothingAndATickOfTheGridThatLosesNothing

set_option autoImplicit false

namespace APFSib.TickForm

open APFOne.Coins

/-- 1. A shift along the axis, by code: 0 is -1, 1 is 0, 2 is +1. -/
def shiftOf : Fin 3 → ℤ
  | 0 => -1
  | 1 => 0
  | 2 => 1

/-- 2. Which output a move takes at an axis's tick. -/
def sideAt (j : Fin 3) (sx sy sz : Bool) : Bool :=
  match j with
  | 0 => sx
  | 1 => sy
  | 2 => sz

/-- 3. The walk's moment along an axis when the tick's first output moves s₁ along it and the second s₂. -/
def momentS (M : M2) (s1 s2 : ℤ) (j : Fin 3) : M2 :=
  bsumM fun sx => bsumM fun sy => bsumM fun sz =>
    mscal ⟨if sideAt j sx sy sz then s1 else s2, 0⟩ (moveM M sx sy sz)

/-- 4. A coin's trace. -/
def mtrace (M : M2) : GI := gadd M.a M.d

/-- 5. No drift: every axis's moment has trace nought. -/
def NoDrift (M : M2) (s1 s2 : ℤ) : Prop := ∀ j : Fin 3, mtrace (momentS M s1 s2 j) = gzero

instance (M : M2) (s1 s2 : ℤ) : Decidable (NoDrift M s1 s2) := by unfold NoDrift; infer_instance

/-- 6. Something moves: some axis's moment is not nought. -/
def Moves (M : M2) (s1 s2 : ℤ) : Prop := ∃ j : Fin 3, momentS M s1 s2 j ≠ ⟨gzero, gzero, gzero, gzero⟩

instance (M : M2) (s1 s2 : ℤ) : Decidable (Moves M s1 s2) := by unfold Moves; infer_instance

/-- 7. A move with the ticks along axes a, then b, then c, taking the output given by its sides at each. -/
def moveOrd (M : M2) (a b c : Fin 3) (sd : Fin 3 → Bool) : M2 :=
  mmul (partM (sd c)) (mmul M (mmul (partM (sd b)) (mmul M (mmul (partM (sd a)) M))))

/-- 7. The walk's moment along an axis with the ticks along axes a, then b, then c. -/
def momentOrd (M : M2) (a b c j : Fin 3) : M2 :=
  bsumM fun s0 => bsumM fun s1 => bsumM fun s2 =>
    mscal (gsgn (sideAt j s0 s1 s2)) (moveOrd M a b c (fun i => sideAt i s0 s1 s2))

/-- 8. Every entry is not nought and of the least weight a Gaussian integer not nought can have. -/
def LeastEntries (M : M2) : Prop := gnorm M.a = 1 ∧ gnorm M.b = 1 ∧ gnorm M.c = 1 ∧ gnorm M.d = 1

end APFSib.TickForm
