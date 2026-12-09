/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-27; not gated, not reviewed)
name: APFSib_CompletedContextsAtAPlaceTurnsThenMakingsAndTheirRecordShares
title: K2's clause 7 part (a) at one place. Sixteen completed contexts of the world of two ways at a place, each the second way turned, then the first way turned, then a making by each way (call 35: a word's action at a place is the word followed by a making there); the four one-way pieces they read back; the coefficients that write a unit of one way from those pieces; and the record share of a completed context on a held joint
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-27 10:12 Pacific: "a word's action at a place means the word followed by a making
 there. proceed." (call 35), and 10:29 Pacific: "proceed", to this seat's next step, clause 7 part (a) (NOTE_from_Sib_K2_clause_8_…_2026-11-27, §3).
 Paper 5 Supplement v7.33, lines 932 to 941 ("Exact APF burden"): "every difference consequential to a committed
 record is separated by an admitted completed context".
status: SUPPLIED definitions. Nothing is derived from the inputs.
statement: in words.
 1. oneIdx i: for each of four one-way pieces, a count of turns onto the next axis (none, none, one, two) and
    the side of the making (with the axis, against it, with it, with it).
 2. hOne i: the piece itself, the turns then the making read back on itself: the adjoint of the turns times
    the making times the turns.
 3. zc a b i: the coefficients that write the unit of one way at row a and column b from the four pieces.
 4. ctxM i j: the completed context of pieces i and j: the second way turned as piece j says, the first way
    turned as piece i says, then the first way's making and the second way's making.
 5. recShare ψ i j: the weight of what that completed context leaves of ψ, over the weight of ψ.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. Nothing here says a record share is a probability.
-/
import Definitions.Def_APFSib_TheJointAtAPlaceAsFourComplexNumbersAndTheMatricesOfWhatActsOnIt

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.TwoWays Matrix Complex

namespace APFSib.Place

/-- 1. The four one-way pieces: how many turns onto the next axis, and the side of the making. -/
def oneIdx : Fin 4 → ℕ × Bool := ![(0, true), (0, false), (1, true), (2, true)]

/-- 2. A one-way piece: the turns, then the making, read back on itself. -/
def hOne (i : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  (relayM ^ (oneIdx i).1)ᴴ * sideM (oneIdx i).2 * relayM ^ (oneIdx i).1

/-- 3. The coefficients that write a unit of one way from the four pieces. -/
noncomputable def zc : Fin 2 → Fin 2 → Fin 4 → ℂ :=
  ![![![1, 0, 0, 0], ![(-1 + I) / 2, (-1 + I) / 2, -I / 2, 1 / 4]],
    ![![(-1 - I) / 2, (-1 - I) / 2, I / 2, 1 / 4], ![0, 1, 0, 0]]]

/-- 4. A completed context: the second way turned, the first way turned, then each way's making. -/
def ctxM (i j : Fin 4) : Matrix Ix Ix ℂ :=
  makingM true (oneIdx i).2 * makingM false (oneIdx j).2 * firstM (relayM ^ (oneIdx i).1) *
    secondM (relayM ^ (oneIdx j).1)

/-- 5. The record share of a completed context on `ψ`. -/
noncomputable def recShare (ψ : Ix → ℂ) (i j : Fin 4) : ℝ :=
  wform (ctxM i j *ᵥ ψ) (ctxM i j *ᵥ ψ) / wform ψ ψ

end APFSib.Place
