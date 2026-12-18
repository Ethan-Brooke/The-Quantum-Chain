/-
APF Foundation Ledger — definition node DRAFT (Sib, 2026-12-17; not gated, not reviewed)
name: APFSib_P10sSectorAsTheChainsJointTheArraysOfTheChainsMapsAndTicksThroughOneSharedLinkField
title: P10's sector as the chain's joint (embedP10, embedConj); the arrays of the chain's maps on one way (the
 conjugation, the operation opOn, the relay, the two parts); and ticks of either way through one shared link field,
 with its gauge change of links, and a tick drawn from two sources
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-17 17:52: "Can we better formalize this?", of this seat's packet on P10 and one
 shared link field (Closet 2b9f524, Sib 583).
status: SUPPLIED definitions, this seat's, on the companion definition file (copied unchanged from Closet 2b9f524).
 embedP10 lays a joint of the chain into the array as blocks [[p, q], [q, -p]], one block for each plate entry
 p + i q; embedConj as blocks [[p, -q], [q, p]]. barM, opM, relayM, partOneM and partTwoM are the arrays of the
 chain's bar, opOn A B, relay and the two parts of trueFrom. tickFirstShared and tickSecondShared move one way from
 the place s p to p across the link L p of one link field read by both ways; gaugeLinks is the gauge change of that
 field; twoSourceTick draws a way's number at p from two places, each through its own array.
statement: embedP10, embedConj, barM, opM, relayM, partOneM, partTwoM, tickFirstShared, tickSecondShared,
 gaugeLinks, twoSourceTick.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheRealJointOfTwoWaysTheSharedTurnItsTwoSectorsAndTheOtherOrderOfOutputs

set_option autoImplicit false

namespace APFSib.TheSharedTurnAndTheTwoSectors

open APFPaper6.TurnRule3 APFPaper6.TwoWays Matrix

/-- A joint of the chain laid into P10's sector: each plate entry p + i q as the block [[p, q], [q, -p]]. -/
def embedP10 (J : Joint2) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![J.1.r, J.1.x, J.1.y, J.1.z; J.1.x, -J.1.r, J.1.z, -J.1.y;
     J.2.r, J.2.x, J.2.y, J.2.z; J.2.x, -J.2.r, J.2.z, -J.2.y]

/-- A joint of the chain laid into the conjugate sector: each plate entry p + i q as the block [[p, -q], [q, p]]. -/
def embedConj (J : Joint2) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![J.1.r, -J.1.x, J.1.y, -J.1.z; J.1.x, J.1.r, J.1.z, J.1.y;
     J.2.r, -J.2.x, J.2.y, -J.2.z; J.2.x, J.2.r, J.2.z, J.2.y]

/-- The array of bar: both parts of a number conjugated. -/
def barM : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1]

/-- The array of opOn A B: the unit on the heading with the axis to A, the unit against it to B. -/
def opM (A B : Num4) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![A.r, -A.x, B.r, -B.x; A.x, A.r, B.x, B.r; A.y, -A.z, B.y, -B.z; A.z, A.y, B.z, B.y]

/-- The array of the relay (the corner). -/
def relayM : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, -1; 0, 1, 1, 0; 1, 0, 0, 1; 0, 1, -1, 0]

/-- The first part of a number (the heading with the axis), as in trueFrom. -/
def partOneM : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

/-- The second part of a number (the heading against the axis), as in trueFrom. -/
def partTwoM : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

/-- The first way moves from s p to p across the link L p of one link field read by both ways. -/
def tickFirstShared {ι : Type} (s : ι → ι) (L : ι → ℕ) (F : ι → ι → Matrix (Fin 4) (Fin 4) ℤ) (p q : ι) :
    Matrix (Fin 4) (Fin 4) ℤ :=
  knockM ^ (L p) * F (s p) q

/-- The second way moves from s q to q across the link L q of the same field. -/
def tickSecondShared {ι : Type} (s : ι → ι) (L : ι → ℕ) (F : ι → ι → Matrix (Fin 4) (Fin 4) ℤ) (p q : ι) :
    Matrix (Fin 4) (Fin 4) ℤ :=
  F p (s q) * (knockM ^ (L q))ᵀ

/-- The links after a gauge change of g p quarter turns at each place (three quarter turns undo one). -/
def gaugeLinks {ι : Type} (s : ι → ι) (g L : ι → ℕ) (p : ι) : ℕ := L p + g p + 3 * g (s p)

/-- The first way's number at p drawn from s p through A p and from t p through B p. -/
def twoSourceTick {ι : Type} (A B : ι → Matrix (Fin 4) (Fin 4) ℤ) (s t : ι → ι)
    (F : ι → ι → Matrix (Fin 4) (Fin 4) ℤ) (p q : ι) : Matrix (Fin 4) (Fin 4) ℤ :=
  A p * F (s p) q + B p * F (t p) q

end APFSib.TheSharedTurnAndTheTwoSectors
