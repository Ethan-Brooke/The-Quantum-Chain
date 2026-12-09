/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-09; not gated, not reviewed)
name: APFOccupant_AContextOfAnyNumberOfHeldRingsItsWaysAFamilyItsTallyAndItsNumberOneGaussianNumberForEachRing
title: A context of any number of rings: its ways, a family, its tally, and its number, one Gaussian number for each ring
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Sib's side pass 7 (definitions f65293e2…2ccc), carried into the master tree with credit: its
 Lean below this header is hers line for line, with two definitions she wrote in her theorem file added at the end
 (toN, threeWays), so that her theorem file holds no definition. The author to the builder, 2026-12-09 10:28 Pacific:
 "I rule yes on all three" (record 140): call 8 restated, "A context is held rings, each read as the number of what
 tells its held states apart"; call 1 leaves, a theorem of the modulator (row 527). Imported: the side and ring (K1);
 the two-modulator reading (signZ); the family on the ring (for toN).
status: SUPPLIED definitions. Nothing here is an input.
statement: in words.
 1. (WayN n) A way at a place with n rings: which ring (its heading), and its two outputs.
 2. (CtxN n) A context of n rings.
 3. (waysN) The ways a context holds: each ring's marks 3 and 7, on that ring's heading, counted once.
 4. (FamilyN n, tallyN) A family of contexts at a point, and the tally it holds.
 5. (numN) A tally's number: one whole Gaussian number for each ring, the sum of its ways' output signs.
 6. (oppN) A way crossed on both outputs.
 7. (knockCtx, knockedN) A context with every ring knocked; a tally with every way knocked.
 8. (countOneN, countTwoN) Counts of a family one and two ways at a time by a table, summed over its members.
 9. (toN) The chain's context of two rings, as a context of rings 0 and 1.
 10. (threeWays) Three held ways on one ring: two of one way, one of another.
note: With n = 2 these are the chain's own context, ways, family, tally and number (row 528, statement 10). Marks 3
 and 7 are what tell a held ring's states apart, up to crossing (row 527); which two are named is a labelling the ends
 do not see (row 420). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or
 that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper5_K1_PutBackUpToAChangeThePerturbationsCannotSee
import Definitions.Def_APFMark_TwoModulatorsReadAsTheNumberOfAPlaceOfTheGridWorld
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Definitions.Def_APFOne_AFamilyOnSpencerBrownsRingContextsOfTwoRingsTheWaysEachHoldsTheTallyTheyHoldTheirCountsAndAFieldOfThem
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false

namespace APFOccupant.AnyRings

open APFPaper5.K1.SideAndRing

/-- 1. A way at a place with `n` rings: its ring, and its two outputs. -/
abbrev WayN (n : ℕ) : Type := Fin n × Bool × Bool

/-- 2. A context of `n` rings. -/
abbrev CtxN (n : ℕ) : Type := Fin n → St

variable {n : ℕ}

/-- 3. The ways a context holds: each ring's marks 3 and 7, on its own heading. -/
def waysN (c : CtxN n) : WayN n → ℤ := fun v => if (c v.1).2 3 = v.2.1 ∧ (c v.1).2 7 = v.2.2 then 1 else 0

/-- 4. A family of contexts at a point. -/
abbrev FamilyN (n : ℕ) : Type := List (CtxN n)

/-- 4. The tally a family holds. -/
def tallyN (fam : FamilyN n) : WayN n → ℤ := (fam.map waysN).sum

/-- 5. A tally's number: one whole Gaussian number for each ring. -/
def numN (t : WayN n → ℤ) : Fin n → GaussianInt :=
  fun k => ∑ ab : Bool × Bool, (t (k, ab) : GaussianInt) * ⟨APFMark.Inside.signZ ab.1, APFMark.Inside.signZ ab.2⟩

/-- 6. A way crossed on both outputs. -/
def oppN (v : WayN n) : WayN n := (v.1, !v.2.1, !v.2.2)

/-- 7. A context with every ring knocked. -/
def knockCtx (c : CtxN n) : CtxN n := fun k => knock (c k)

/-- 7. A tally with every way knocked: each way's count moved to the way it knocks to. -/
def knockedN (t : WayN n → ℤ) : WayN n → ℤ := fun v => t (v.1, v.2.2, !v.2.1)

/-- 8. A count of a family one way at a time against a tally, by a table, summed over its members. -/
def countOneN (P : WayN n → WayN n → ℤ) (m : WayN n → ℤ) (fam : FamilyN n) : ℤ :=
  (fam.map fun c => ∑ v, ∑ v', waysN c v * P v v' * m v').sum

/-- 8. A count of a family two ways at a time, by a table, summed over every pair of its members. -/
def countTwoN (P : WayN n → WayN n → ℤ) (fam : FamilyN n) : ℤ :=
  (fam.map fun c => (fam.map fun c' => ∑ v, ∑ v', waysN c v * P v v' * waysN c' v').sum).sum

/-- The chain's context of two rings, as a context of rings 0 and 1. -/
def toN (c : APFOne.FamilyOnTheRing.Ctx2) : CtxN 2 := ![c.1, c.2]

/-- Three held ways on one ring: two of one way, one of another. -/
def threeWays : WayN 1 → ℤ := fun v => (if v = (0, false, false) then 2 else 0) + (if v = (0, true, false) then 1 else 0)

end APFOccupant.AnyRings
