/-
APF Foundation Ledger — definition node (Sib, Closet research, 2026-12-12; not gated, not reviewed, not proposed for landing)
name: APFSib_TheOutputsOfAContextOfNHeldRingsARearrangementTheCommonKnockARingPermutationWithEachRingKnockedAndTheRingsPhases
title: The outputs of a context of n held rings; a rearrangement of them; the common knock; a ring permutation with
 each ring knocked; and the rings' phases
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: MSG builder 367 (23:14): "Sib: record 144's four ends (the two K2 ends and the two heading-turn ends, through D
 and headTurn) are what record 193 would carry. If you see an end it does not reach, please say." Record 193 (23:12):
 C1, a hold of a context rearranges the listed outputs of its held rings, each turned over or not, and respects the
 common knock (R 177). Pass 646 (TEE_UP 23:10): on two rings, by script, 32 of the 384 rearrangements respect the
 common knock. Used: the master's RMove, rmat and ract (the ends' moves: knock one ring, D k; exchange the rings, P
 sigma), and headTurn.
status: DEFINITIONS. Eleven.
statement: in words.
 1. (Outs) The outputs of a context of n held rings: ring r's mark 3 at (r, false), its mark 7 at (r, true). On a held
    ring the two outputs fix the state (four held states), so these are the held contexts.
 2. (rearr) A rearrangement of the listed outputs, each turned over or not: place p takes the output at pi p, turned
    over where s p.
 3. (cknock) The common knock: every ring's (mark 3, mark 7) goes to (not mark 7, mark 3) (row 415; pass 645).
 4. (mono) A ring permutation with each ring knocked: ring r takes ring sigma r's two outputs, knocked none, once,
    twice or three times as (b r, c r) is (false, false), (true, true), (false, true) or (true, false).
 5. (ph, phases) A held ring's quarter-turn phase, read from its two outputs, under which one knock is a factor i.
    The anchor (which pair reads 1) is a choice; another anchor changes every map below by a diagonal of units.
 6. (unitOf, knocksOf) The unit, and the number of knocks, that (b, c) stands for.
 7. (monoRun) The run of the ends' own moves for (sigma, b, c): each ring knocked its number of times, after the
    exchange sigma.
 8. (Respects) A step on the outputs that respects the common knock.
 9. (Realises) A matrix on the phases is realised by a rearrangement of the outputs that respects the common knock.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_RunsOfRingKnocksAndRingExchangesOnNRingsTheirMatrixAndOneRingPerColumn

set_option autoImplicit false

namespace APFSib.MobiusOccupant.ContextHoldReach

open Complex APFOccupant.RingWordsSpread

variable {n : ℕ}

/-- 1. The outputs of a context of n held rings: ring r's mark 3 at (r, false), its mark 7 at (r, true). -/
abbrev Outs (n : ℕ) := Fin n × Bool → Bool

/-- 2. A rearrangement of the outputs, each turned over or not. -/
def rearr (π : Equiv.Perm (Fin n × Bool)) (s : Fin n × Bool → Bool) (o : Outs n) : Outs n :=
  fun p => xor (o (π p)) (s p)

/-- 3. The common knock: every ring's (mark 3, mark 7) to (not mark 7, mark 3). -/
def cknock (o : Outs n) : Outs n := fun p => xor (o (p.1, !p.2)) (!p.2)

/-- 4. Ring r takes ring σ r's two outputs, knocked as (b r, c r) says. -/
def mono (σ : Equiv.Perm (Fin n)) (b c : Fin n → Bool) (o : Outs n) : Outs n :=
  fun p => xor (o (σ p.1, xor p.2 (b p.1))) (xor (c p.1) (p.2 && b p.1))

/-- 5. A held ring's quarter-turn phase, from (mark 3, mark 7). -/
def ph : Bool → Bool → ℂ
  | false, false => 1
  | true, false => I
  | true, true => -1
  | false, true => -I

/-- 5. The phases of a context's rings. -/
def phases (o : Outs n) : Fin n → ℂ := fun r => ph (o (r, false)) (o (r, true))

/-- 6. The unit that (b, c) stands for. -/
def unitOf : Bool → Bool → ℂ
  | false, false => 1
  | true, true => I
  | false, true => -1
  | true, false => -I

/-- 6. How many knocks (b, c) stands for. -/
def knocksOf : Bool → Bool → ℕ
  | false, false => 0
  | true, true => 1
  | false, true => 2
  | true, false => 3

/-- 7. The run of the ends' own moves for (σ, b, c): the knocks, after the exchange σ (a run's head is done last). -/
def monoRun (σ : Equiv.Perm (Fin n)) (b c : Fin n → Bool) : List (RMove n) :=
  ((List.finRange n).flatMap fun r => List.replicate (knocksOf (b r) (c r)) r).map RMove.knock ++ [RMove.exch σ]

/-- 8. A step that respects the common knock. -/
abbrev Respects (f : Outs n → Outs n) : Prop := ∀ o, f (cknock o) = cknock (f o)

/-- 9. A matrix on the phases realised by a rearrangement that respects the common knock. -/
abbrev Realises (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ π s, Respects (rearr π s) ∧ ∀ o : Outs n, phases (rearr π s o) = Matrix.mulVec M (phases o)

end APFSib.MobiusOccupant.ContextHoldReach
