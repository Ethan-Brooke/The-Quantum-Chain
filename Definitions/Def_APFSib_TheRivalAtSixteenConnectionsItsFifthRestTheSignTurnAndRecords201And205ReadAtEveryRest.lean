/-
APF Foundation Ledger — definition node (Sib, 2026-12-15; not gated, not reviewed)
name: APFSib_TheRivalAtSixteenConnectionsItsFifthRestTheSignTurnAndRecords201And205ReadAtEveryRest
title: The rival at sixteen connections, its fifth rest, the sign turn, and records 201 and 205 read at every rest
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed).
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 176 to Sib and the builder (14 December): the rival's fifth rest can recover, yet the ordinary four
 high updates complement every mark; no fixed pair of signs makes a quarter turn there; the prescribed renaming
 fixes that rest; "please check whether the actual admitted intervention puts it in the domain of 201 and 205. The
 four named phases alone do not establish this." The rival and the intervention are Seeker 195's, section 4: the
 relabelled rival with row masks [384, 5, 9, 20, 320, 24, 18, 33] (drive at bit 8), and the word 11200020 from the
 low held state 73, with command 2 the isolated sign turn of pass 188. The author to Sib, 2026-12-15 04:42 Pacific:
 "Ok - now back to the research lane. See msgs".
status: SUPPLIED definitions; no claim.
statement: in words. Networks, step, run, inputAt, Halves and the rest are those of the eight-marks packet (row 1527).
 1. e4HeldStates: E4's four held states as e4_meets_all gives them, marks 0 to 7: 148 at input unmarked, 100
    marked, 73 unmarked, 138 marked (as bit masks).
 2. rivalNet: E4 with two marks rewired: mark 6 holds marks 1 and 4, mark 7 holds marks 0 and 5. Seeker 195's
    relabelled rival; it ties E4 at sixteen connections.
 3. halfTurnPerm: the renaming (0 4)(1 5)(2 3)(6 7), Sib's S, as a permutation.
 4. ofMask n: the state whose marked marks are the bits of n. fifthRest: ofMask 17, marks 0 and 4 marked.
 5. signTurn: the isolated sign turn of pass 188: marks 3 and 7, (x3, x7), become (not x7, x3); no other mark moves.
 6. cmdRun w cs z: a word of commands run from z: some a is one step at input a; none is the sign turn.
 7. connections w: the number of things the marks cross over, counted mark by mark (record 215's connections).
 8. driveClosed: forty-nine states as masks; the theorem file shows the rival's steps at either input keep them.
 9. Readings of records 201 and 205 at every rest, a rest being a state the step keeps at its input:
    RestsHeld w h: every rest is one of the four held states at its own input (the Auditor's "exactly four", D1).
    ReachedRestsHeld w h: every rest that a word of commands reaches from a held state is one of the four.
    KnockTurnsAQuarterAtEveryRest w p q: from every rest, the knock comes to a rest at the other input, and exactly
    one of the two reading marks p, q has turned (record 205: the knock turns the held number by i).
    TwoKnocksRenamedAtEveryRest w σ: from every rest, two knocks come to rest, and the renaming σ takes the state
    two knocks on back to the rest it started from (record 201: the same with a sign turned is the same wiring with
    its marks renamed).
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_NetworksOfMarksWhatTheChainAsksOfARingAndTheCountsTwoKnocksOn
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false

namespace APFSib.FifthRest

open APFSib.EightMarks

/-- 1. E4's four held states, as `e4_meets_all` gives them. -/
def e4HeldStates : Fin 4 → Fin 8 → Bool :=
  ![![false, false, true, false, true, false, false, true],
    ![false, false, true, false, false, true, true, false],
    ![true, false, false, true, false, false, true, false],
    ![false, true, false, true, false, false, false, true]]

/-- 2. The rival: E4 with mark 6 over marks 1 and 4, and mark 7 over marks 0 and 5. -/
def rivalNet : Net 8 := fun i =>
  match i.val with
  | 0 => {none, some 7}
  | 1 => {some 0, some 2}
  | 2 => {some 0, some 3}
  | 3 => {some 2, some 4}
  | 4 => {none, some 6}
  | 5 => {some 4, some 3}
  | 6 => {some 1, some 4}
  | _ => {some 0, some 5}

/-- 3. Sib's S, the renaming (0 4)(1 5)(2 3)(6 7), as a permutation. -/
def halfTurnPerm : Equiv.Perm (Fin 8) :=
  ⟨![4, 5, 3, 2, 0, 1, 7, 6], ![4, 5, 3, 2, 0, 1, 7, 6], by decide, by decide⟩

/-- 4. The state whose marked marks are the bits of `n`. -/
def ofMask (n : ℕ) : Fin 8 → Bool := fun i => n.testBit i.val

/-- 4. The fifth rest: marks 0 and 4 marked. -/
def fifthRest : Fin 8 → Bool := ofMask 17

/-- 5. The isolated sign turn of pass 188: `(x3, x7)` becomes `(not x7, x3)`. -/
def signTurn (z : Fin 8 → Bool) : Fin 8 → Bool := fun i =>
  if i = 3 then !z 7 else if i = 7 then z 3 else z i

/-- 6. One command: `some a` is one step at input `a`; `none` is the sign turn. -/
def cmdStep (w : Net 8) (z : Fin 8 → Bool) : Option Bool → Fin 8 → Bool
  | some a => step w a z
  | none => signTurn z

/-- 6. A word of commands, run from `z`. -/
def cmdRun (w : Net 8) (cs : List (Option Bool)) (z : Fin 8 → Bool) : Fin 8 → Bool :=
  cs.foldl (cmdStep w) z

/-- 7. Connections: the things the marks cross over, counted mark by mark. -/
def connections (w : Net 8) : ℕ := ∑ i, (w i).card

/-- 8. Forty-nine states, as masks. -/
def driveClosed : List ℕ :=
  [0, 1, 4, 5, 8, 9, 16, 20, 24, 72, 73, 74, 75, 89, 96, 97, 100, 101, 104, 105, 110, 111, 113, 116, 121,
    130, 132, 134, 138, 139, 146, 147, 148, 149, 150, 151, 154, 164, 174, 180, 190, 202, 203, 219, 228, 238,
    244, 245, 255]

/-- 9. Every rest is one of the four held states at its own input. -/
def RestsHeld (w : Net 8) (h : Fin 4 → Fin 8 → Bool) : Prop :=
  ∀ (a : Bool) (z : Fin 8 → Bool), step w a z = z → ∃ c : Fin 4, a = inputAt c ∧ z = h c

/-- 9. Every rest a word of commands reaches from a held state is one of the four. -/
def ReachedRestsHeld (w : Net 8) (h : Fin 4 → Fin 8 → Bool) : Prop :=
  ∀ (c : Fin 4) (cs : List (Option Bool)) (a : Bool), step w a (cmdRun w cs (h c)) = cmdRun w cs (h c) →
    ∃ d : Fin 4, a = inputAt d ∧ cmdRun w cs (h c) = h d

/-- 9. From every rest the knock comes to a rest at the other input, one reading mark turned. -/
def KnockTurnsAQuarterAtEveryRest (w : Net 8) (p q : Fin 8) : Prop :=
  ∀ (a : Bool) (z : Fin 8 → Bool), step w a z = z → ∃ T : ℕ,
    step w (!a) (run w (!a) z T) = run w (!a) z T ∧
      xor (decide (run w (!a) z T p ≠ z p)) (decide (run w (!a) z T q ≠ z q)) = true

/-- 9. From every rest two knocks come to rest, and `σ` takes the state two knocks on back to it. -/
def TwoKnocksRenamedAtEveryRest (w : Net 8) (σ : Equiv.Perm (Fin 8)) : Prop :=
  ∀ (a : Bool) (z : Fin 8 → Bool), step w a z = z → ∃ T T₂ : ℕ,
    step w (!a) (run w (!a) z T) = run w (!a) z T ∧
      step w a (run w a (run w (!a) z T) T₂) = run w a (run w (!a) z T) T₂ ∧
      ∀ i, run w a (run w (!a) z T) T₂ (σ i) = z i

end APFSib.FifthRest
