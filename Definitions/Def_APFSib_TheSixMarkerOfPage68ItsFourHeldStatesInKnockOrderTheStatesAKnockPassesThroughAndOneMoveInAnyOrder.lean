/-
APF Foundation Ledger — definition node (Sib, Closet research, 2026-12-12; not gated, not reviewed, not proposed for landing)
name: APFSib_TheSixMarkerOfPage68ItsFourHeldStatesInKnockOrderTheStatesAKnockPassesThroughAndOneMoveInAnyOrder
title: The six-marker of page 68 (the archive's sixStep): its four held states in the order a knock runs them,
 the states a knock from each can pass through in any order, and one move of it in any order
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab; none is used here.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-12 17:11 Pacific, "Yes", to this seat's offer of 16:35: put the comparison of
 Spencer-Brown's two modulators into Lean, and search for the smallest network of two-entry marks that holds,
 halves and is read by two marks. A direction; not a ruling. The archive's nor3 and sixStep
 (Def_LawsOfForm_Modulator) are used as they stand; that sixStep transcribes page 68 is the archive's reading.
status: SUPPLIED definitions, of this seat's. sixHeld and sixKnockReach are lists computed by a script
 (search/six_marker_trace.py); the theorem file proves what is claimed of them. Nothing is derived from the inputs.
statement: in words.
 1. sixHeld: the four held states of the six-marker, numbered in the order a knock runs them.
 2. sixInput: the input each is held at: unmarked for 0 and 2, marked for 1 and 3.
 3. TurnsSomeSix: one move in any order, as TurnsSome is for eightStep: at least one marker changes, and each
    marker either stays or takes the value the step gives it.
 4. sixKnockReach: for each p, the states a knock from held state p (the input crossed to sixInput (p + 1))
    can pass through, moving in any order.
note: The numbering of the held states starts where the archive's Circuits proof starts (base6). No lane. No claim
 that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that
 K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_LawsOfForm_Modulator
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false

namespace APFSib.TwoModulators

open LawsOfForm

/-- 1. The six-marker's four held states, in the order a knock runs them. -/
def sixHeld : Fin 4 → Fin 6 → Bool :=
  ![![false, false, true, false, true, false],
    ![false, false, false, true, false, false],
    ![false, true, false, false, false, true],
    ![true, false, false, false, false, true]]

/-- 2. The input each held state is held at. -/
def sixInput (p : Fin 4) : Bool := decide (p.val % 2 = 1)

/-- 3. One move of the six-marker in any order. -/
def TurnsSomeSix (a : Bool) (s s' : Fin 6 → Bool) : Prop :=
  s' ≠ s ∧ ∀ i, s' i = s i ∨ s' i = sixStep a s i

/-- 4. The states a knock from held state p can pass through, in any order. -/
def sixKnockReach : Fin 4 → List (Fin 6 → Bool) :=
  ![[![false, false, true, false, true, false],
     ![false, false, false, false, true, false],
     ![false, false, false, true, false, false],
     ![false, false, false, true, true, false],
     ![true, false, false, false, true, false],
     ![true, false, false, true, false, false],
     ![true, false, false, true, true, false]],
    [![false, false, false, true, false, false],
     ![false, true, false, true, false, false],
     ![false, true, false, false, false, false],
     ![false, true, false, false, false, true]],
    [![false, true, false, false, false, true],
     ![false, false, false, false, false, true],
     ![true, false, false, false, false, true]],
    [![true, false, false, false, false, true],
     ![true, false, true, false, false, true],
     ![false, false, true, false, false, true],
     ![true, false, true, false, false, false],
     ![false, false, true, false, false, false],
     ![true, false, true, false, true, false],
     ![false, false, true, false, true, false]]]

end APFSib.TwoModulators
