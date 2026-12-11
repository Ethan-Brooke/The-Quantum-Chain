/-
APF Foundation Ledger — definition node (Sib, atom pass 2, 2026-12-11; not gated, not reviewed)
name: APFSib_TwoRingsKnockedTogetherAReadingOfTheFirstOutputAndAProcessThatKeepsARecordWhenItMovesAPairForAtomPass2
title: Two rings knocked together, a reading of the first output, and a process that keeps a record when it moves a
 pair: the worlds of atom pass 2
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences the worlds are about are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: builder 299 (2026-12-11 14:55): atom pass 2 failed the gate because its theorem file held three definitions.
 They are moved here unchanged, with their docstrings. Built on the master's knock on a place's two outputs.
status: SUPPLIED definitions. Nothing here is an input.
statement: in words.
 1. (knockBoth) Two rings knocked together.
 2. (firstOutput) The controls' reading: the first output. The knock changes it.
 3. (keepsWhenMoving) A process keeps record j exactly when it moves some pair.
note: These are the worlds of atom pass 2's item 5 and controls 6 to 9, and nothing else. No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or
 any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper5_K2_AHoldIsARunOfKnocksTheKnockOnAPlacesTwoOutputsDoneSomeNumberOfTimes

set_option autoImplicit false

namespace APFSib.RecordBlindRoute

open APFPaper5.K2.RunOfKnocks

/-- Two rings knocked together. -/
def knockBoth (s : (Bool × Bool) × (Bool × Bool)) : (Bool × Bool) × (Bool × Bool) := (knock s.1, knock s.2)

/-- The controls' reading: the first output. The knock changes it. -/
def firstOutput : Fin 3 → Bool × Bool → Bool := fun _ p => p.1

/-- A process keeps record `j` exactly when it moves some pair. -/
def keepsWhenMoving (j : Fin 3) : (Bool × Bool → Bool × Bool) → Fin 3 → Prop :=
  fun P k => k = j ∧ ∃ s, P s ≠ s

end APFSib.RecordBlindRoute
