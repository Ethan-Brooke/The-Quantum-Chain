/-
APF Foundation Ledger — definition node (Sib, Closet research, 2026-12-13; not gated, not reviewed, not proposed for landing)
name: APFSib_OnTwoRingsNumbersTheExchangeAKnockOfEachRingAMapByAGaussianNumberOnEachRingAndTheSumAndTheDifference
title: On two rings' numbers: the exchange, a knock of each ring, a map by a Gaussian number on each ring, and the
 sum and the difference
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder's tee-up of 07:35 (filed 07:27), "Beside these": by hand, relay ∘ σ = diag(i, −i) ∘ σ ∘ relay
 on two rings. This packet's sixteenth file (placeNum, turnRings, quarter).
status: SUPPLIED definitions. Nothing here is an input.
statement: in words. On two rings' numbers w:
 1. (exch) the rings exchanged;
 2. (knock0, knock1) the first ring's number, or the second's, times i;
 3. (scaleBoth) a Gaussian number on each ring, each ring's number times its own;
 4. (sumDiff) the sum of the two, and the first less the second.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TwoHeldRingsNumbersAsTheNumberOfAPlaceOfTheGridWorldWhatAFamilyOfContextsPutsAtAPlaceTheGridsTurnReadOnTheRingsAndAKnockOfOneRing

set_option autoImplicit false

namespace APFSib.MobiusOccupant.RingsAsFields

/-- 1. The rings exchanged. -/
def exch (w : Fin 2 → GaussianInt) : Fin 2 → GaussianInt := ![w 1, w 0]

/-- 2. The first ring knocked: its number times i. -/
def knock0 (w : Fin 2 → GaussianInt) : Fin 2 → GaussianInt := ![quarter * w 0, w 1]

/-- 2. The second ring knocked: its number times i. -/
def knock1 (w : Fin 2 → GaussianInt) : Fin 2 → GaussianInt := ![w 0, quarter * w 1]

/-- 3. A Gaussian number on each ring: each ring's number times its own. -/
def scaleBoth (a b : GaussianInt) (w : Fin 2 → GaussianInt) : Fin 2 → GaussianInt := ![a * w 0, b * w 1]

/-- 4. The sum of the two rings' numbers, and the first less the second. -/
def sumDiff (w : Fin 2 → GaussianInt) : Fin 2 → GaussianInt := ![w 0 + w 1, w 0 - w 1]

end APFSib.MobiusOccupant.RingsAsFields
