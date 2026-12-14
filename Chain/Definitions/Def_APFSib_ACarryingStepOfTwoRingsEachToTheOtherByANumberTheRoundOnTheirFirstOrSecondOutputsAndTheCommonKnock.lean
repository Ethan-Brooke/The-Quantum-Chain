/-
APF Foundation Ledger — definition node (Sib, Closet research, 2026-12-12; not gated, not reviewed, not proposed for landing)
name: APFSib_ACarryingStepOfTwoRingsEachToTheOtherByANumberTheRoundOnTheirFirstOrSecondOutputsAndTheCommonKnock
title: A carrying step of two rings, each to the other by a number; the round on their first outputs or on their
 second outputs alone; and the common knock on two rings
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder's MSG 355 (2026-12-12 19:40), task T1: is the knock on a ring's two marks and the heading turn
 on two rings one round at two levels, and does "any two rings may be taken round" come from something counted?
 Read against the master's headTurn (Sib K2 pass 7) and the occupant's ring words (D, P).
status: SUPPLIED definitions. Nothing here is an input.
statement: carryStep j k u w: ring k's number goes to ring j times w, ring j's to ring k times u, every other ring
 stays. roundOnFirstOutputs and roundOnSecondOutputs: the round (a, b) to (-b, a) on the two rings' first outputs
 (the numbers' real parts) or on their second outputs (imaginary parts) alone. commonKnock: both rings times i.
note: Reading a ring's number's two parts as its two outputs is a reading: the modulator's quarter-turn theorem on
 file steps its two outputs as times i steps a number's two parts. It is not typed here.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheHeadingTurnOfTwoRingsOfAContextAndTheRealAlgebraTheRingKnocksAndHeadingTurnsGenerate

set_option autoImplicit false

namespace APFSib.MobiusOccupant

open Matrix

variable {n : ℕ}

/-- A step that carries ring `k`'s number to ring `j` times `w`, and ring `j`'s number to ring `k` times `u`,
and leaves every other ring's number where it is. -/
def carryStep (j k : Fin n) (u w : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  of fun a b => if a = j ∧ b = k then w else if a = k ∧ b = j then u
    else if a = b ∧ a ≠ j ∧ a ≠ k then 1 else 0

/-- The round on the first outputs of two rings: the second ring's first output, crossed, goes to the first ring's,
and the first ring's goes to the second's; the second outputs stay where they are. -/
def roundOnFirstOutputs (x : ℂ × ℂ) : ℂ × ℂ :=
  (⟨-x.2.re, x.1.im⟩, ⟨x.1.re, x.2.im⟩)

/-- The round on the second outputs of two rings, the first outputs staying where they are. -/
def roundOnSecondOutputs (x : ℂ × ℂ) : ℂ × ℂ :=
  (⟨x.1.re, -x.2.im⟩, ⟨x.2.re, x.1.im⟩)

/-- The common knock on two rings: each ring's number times i. -/
def commonKnock (x : ℂ × ℂ) : ℂ × ℂ := (Complex.I * x.1, Complex.I * x.2)

end APFSib.MobiusOccupant
