/-
APF Foundation Ledger — private research, Sib
name: APFSib_TheSpanOfK1sFourRestsTheKnockOnTalliesAndTheirGaussianReading
title: The span of K1's four rests, the knock on tallies of rests, and their reading as Gaussian integers
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Builder 536, item 2, layer 1 (the author's word of 22:18 and 22:34). K1's ring and its four rests as in the
 light clock (rows 3421 to 3425): a knock takes each rest one on, and two knocks cross both of a rest's outputs.
 Oriented multiplicity (the installed sentence), with a rest's reverse read as both its outputs crossed, as `oppN`
 reads a way's reverse. Record 104 for the exchange as the half turn.
status: definitions only (Mathlib's Gaussian integers; a tally of the four rests).
statement: Supplied definitions.
 1. turnI: the Gaussian integer i.
 2. restTally: a tally of rests, a whole count for each of the four rests.
 3. restWithCrossing j: rest j beside its crossing, rest j + 2.
 4. restReading: a tally read as one Gaussian integer, rest j counting as i to the j.
 5. knockTally: the tally after every rest is knocked one on.
 6. twoCopies, diagTurn, swapCopies: two copies of the plane, the quarter turn on both, and the exchange of the copies.
 7. reread u v L: a map between two planes read with the source reference changed by u and the target reference by v.
 8. mirrorMap: the mirror of the plane, each number to its conjugate (the turn read the other way round).
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.GroupTheory.QuotientGroup.Basic

set_option autoImplicit false

namespace APFSib.Commutant

/-- 1. The Gaussian integer `i`. -/
def turnI : GaussianInt := ⟨0, 1⟩

/-- 2. A tally of rests: a whole count for each of the four rests. -/
abbrev RestTally := Fin 4 → ℤ

/-- 3. Rest `j` beside its crossing, rest `j + 2`. -/
def restWithCrossing (j : Fin 4) : RestTally := fun k => if k = j then 1 else if k = j + 2 then 1 else 0

/-- 4. A tally read as one Gaussian integer: rest `j` counts as `i ^ j`. -/
def restReading : RestTally →+ GaussianInt where
  toFun t := ⟨t 0 - t 2, t 1 - t 3⟩
  map_zero' := by ext <;> simp
  map_add' s t := by ext <;> simp <;> ring

/-- 5. The tally after every rest is knocked one on. -/
def knockTally (t : RestTally) : RestTally := fun k => t (k - 1)

/-- 6. Two copies of the plane. -/
abbrev TwoCopies := GaussianInt × GaussianInt

/-- 6. The quarter turn on both copies. -/
def diagTurn (p : TwoCopies) : TwoCopies := (turnI * p.1, turnI * p.2)

/-- 6. The exchange of the two copies. -/
def swapCopies (p : TwoCopies) : TwoCopies := (p.2, p.1)

/-- 7. A map read with the source reference changed by `u` and the target reference by `v`. -/
def reread (u v : GaussianInt) (L : GaussianInt →+ GaussianInt) : GaussianInt →+ GaussianInt :=
  (AddMonoidHom.mulLeft v).comp (L.comp (AddMonoidHom.mulLeft u))

/-- 8. The mirror of the plane: each number to its conjugate. -/
def mirrorMap : GaussianInt →+ GaussianInt where
  toFun z := ⟨z.re, -z.im⟩
  map_zero' := by ext <;> simp
  map_add' a b := by
    ext <;> simp only [Zsqrtd.re_add, Zsqrtd.im_add]
    ring

end APFSib.Commutant
