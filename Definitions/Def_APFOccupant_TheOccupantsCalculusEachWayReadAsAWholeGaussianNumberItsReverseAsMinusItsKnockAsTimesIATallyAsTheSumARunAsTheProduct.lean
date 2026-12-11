/-
APF Foundation Ledger — definition node DRAFT, (Sib, 2026-12-09; carried into the master tree by the builder, 2026-12-09 14:35; not gated, not reviewed). Side-tree file sha256 080ecf1a076225497cee1f5996475a8d548980f25a5f08c866784e3833f3d6b6; the builder carried it into the master tree on the author's word to this seat, 2026-12-09 14:30 Pacific ("Confirmed proceed", confirming the rulings Sib relays in MSG 282 and 284, and her ask to carry side passes 8 and 9). The code below this header is hers, unchanged but for import paths moved from the candidate tree to the master
name: APFOccupant_TheOccupantsCalculusEachWayReadAsAWholeGaussianNumberItsReverseAsMinusItsKnockAsTimesIATallyAsTheSumARunAsTheProduct
title: The occupant's calculus, a candidate description for a test world: each way read as a whole Gaussian number,
 its reverse as minus, its knock as times i; a tally read as the sum, a run as the product
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-09 07:19 Pacific: "I think a complete description of the
 occupant would include its correct calculus - yes draft it"; 07:23: "Cool, go for it". Sib's DRAFT of 07:40 (the 27
 calls and 3 inputs sorted as descriptions of the occupant), §2: three operations. Kauffman and Collings, "The BF
 Calculus and the Square Root of Negation" (the knock as i). James, "A Calculus of Number Based on Spatial Forms"
 (side by side as addition, an inverse boundary).
status: SUPPLIED definitions, for a test. Nothing here is an input and nothing is installed.
statement: in words.
 1. (OccupantCalculus) A reading of the ways of a kind W as whole Gaussian numbers, with a way's reverse read as minus
    the way and a way knocked read as i times the way. This is the description; it is assumed, not derived.
 2. (OccupantCalculus.ofTally) A tally of ways read as the sum of its ways' numbers, each as often as it is held:
    operation 1, side by side.
 3. (OccupantCalculus.ofRun) A run of links read as the product of the links' numbers in order: operation 2, along a
    run.
note: Spencer-Brown's arithmetic is not this calculus: it calls (row 517, statement 9). The description is said of
 the occupant's readings, beside the basement's calculus of the mark, not in place of it. No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or
 any of their clauses, is discharged.
-/
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false

namespace APFOccupant

open GaussianInt

/-- 1. The occupant's calculus on ways of a kind `W`: each way read as a whole Gaussian number, its reverse as minus
it, and the way knocked as `i` times it. -/
structure OccupantCalculus (W : Type*) where
  rev : W → W
  knock : W → W
  num : W → GaussianInt
  num_rev : ∀ w, num (rev w) = -num w
  num_knock : ∀ w, num (knock w) = ⟨0, 1⟩ * num w

namespace OccupantCalculus

variable {W : Type*}

/-- 2. A tally of ways, read side by side: the sum of the ways' numbers, each as often as it is held. -/
def ofTally [Fintype W] (C : OccupantCalculus W) (t : W → ℤ) : GaussianInt := ∑ w, (t w : GaussianInt) * C.num w

/-- 3. A run of links, read along it: the product of the links' numbers in order. -/
def ofRun (links : List GaussianInt) : GaussianInt := links.prod

end OccupantCalculus

end APFOccupant
