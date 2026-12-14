/-
APF Foundation Ledger — definition node (Sib, Closet research, 2026-12-13; not gated, not reviewed, not proposed for landing)
name: APFSib_TheSearchOfEveryNetworkOfMarksByTheWaysItsMarksReadAndItsKnocksAsRunsEachStepToAnyNextStateThePointsAllow
title: The search of every network of marks without C: by the ways its marks read on the four held states, sorted,
 and by its four knocks as runs, each step to any next state the points so far allow
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences are read from FOUNDATION_INPUTS 2026-12-13.1; none is used here.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 20:16 Pacific, "Do both" (a direction; not a ruling), on the builder's two
 questions in his audit of record 201: does any network meet A, B, Q, C and the literal reading; and with C
 dropped, is eight still the least under A, B, Q and S. A search of this seat's, written to be run by the kernel
 (decide +kernel); nothing here is trusted: the theorem file proves that it finds every network that meets A, B,
 Q and the counts two knocks on, with no condition on how many marks turn in a step.
status: SUPPLIED definitions, of this seat's. What is claimed of them is proved in the theorem files.
statement: in words. States are numbers: bit i is mark i. A point is a state, an input and the next state: the
 state the step takes it to.
 1. reqNext, fullNext: at a point, the value mark i's cross must have (its value in the next state), and the
    point as one number (bit 0 the input, bit k + 1 mark k).
 2. blockedNext, markOkNext, feasibleNext: for every mark, the things that are unmarked wherever the mark must be
    marked (the most the mark could hold) include, at every point where the mark must be unmarked, a marked one.
 3. okZero, allowOne, nexts: the next states the points allow, one mark at a time: for each mark, each value that
    keeps that mark makeable (unmarked: some thing it may hold is marked at the new point; marked: every point
    where it must be unmarked keeps such a thing once the new point's things are barred), and every way of putting
    the marks' values together.
 4. dfsNext: the four knocks in turn, from each held state, each step to a next state the points allow, never
    back to a state of the same knock; true when the fourth knock reaches the first state.
 5. heldPtsNext: the four held points, each state its own next state.
 6. searchFrom n rests, searchNext n: some sorted list of ways passes the counts, its held points are feasible,
    and its knocks are found. searchFrom runs over a given list of the other ways (so the kernel's run can be
    cut into parts); searchNext runs over all of them. The lists, the four ways, the counts and the held states
    are the C search's (sortedLists, withTheFour, countsOk, stateOf), unchanged.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheSearchOfEveryNetworkOfMarksByTheWaysItsMarksReadAndItsKnocksOneMarkAtATime

set_option autoImplicit false

namespace APFSib.EightMarks

/-- 1. The value mark `i`'s cross must have at a point: its value in the next state. -/
def reqNext (i : ℕ) (pt : ℕ × Bool × ℕ) : Bool := pt.2.2.testBit i

/-- 1. A point as one number: bit 0 is the input, bit `k + 1` is mark `k`. -/
def fullNext (pt : ℕ × Bool × ℕ) : ℕ := Nat.bit pt.2.1 pt.1

/-- 2. The things marked at some point where mark `i` must be marked, as one number. -/
def blockedNext (i : ℕ) : List (ℕ × Bool × ℕ) → ℕ
  | [] => 0
  | pt :: pts => if reqNext i pt then fullNext pt ||| blockedNext i pts else blockedNext i pts

/-- 2. Mark `i` can be made: wherever it must be unmarked, some thing never blocked is marked. -/
def markOkNext (n i : ℕ) (pts : List (ℕ × Bool × ℕ)) : Bool :=
  pts.all fun pt => reqNext i pt || (fullNext pt &&& ((2 ^ (n + 1) - 1) ^^^ blockedNext i pts)) != 0

/-- 2. Every mark can be made. -/
def feasibleNext (n : ℕ) (pts : List (ℕ × Bool × ℕ)) : Bool :=
  (List.range n).all fun i => markOkNext n i pts

/-- 3. At a point whose input and state make `full`, mark `k` may be unmarked: some thing it may hold is marked
there (`bl` is what it may not hold). -/
def okZero (n bl full : ℕ) : Bool := (full &&& ((2 ^ (n + 1) - 1) ^^^ bl)) != 0

/-- 3. Mark `k` may be marked at a point whose input and state make `full`: every point where it must be unmarked
keeps a marked thing it may hold. -/
def allowOne (n k : ℕ) (pts : List (ℕ × Bool × ℕ)) (full : ℕ) : Bool :=
  pts.all fun pt => reqNext k pt || okZero n (full ||| blockedNext k pts) (fullNext pt)

/-- 3. The next states from `z` at input `a` that the points allow, built over the marks below `m`. -/
def nexts (n : ℕ) (pts : List (ℕ × Bool × ℕ)) (z : ℕ) (a : Bool) : ℕ → List ℕ
  | 0 => [0]
  | m + 1 => (nexts n pts z a m).flatMap fun y =>
      (if okZero n (blockedNext m pts) (Nat.bit a z) then [y] else []) ++
        (if allowOne n m pts (Nat.bit a z) then [y + 2 ^ m] else [])

/-- 4. The four knocks as runs. -/
def dfsNext (n : ℕ) (hs : ℕ → ℕ) : ℕ → ℕ → ℕ → List ℕ → List (ℕ × Bool × ℕ) → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, c, z, vis, pts =>
    if z = hs (c + 1) then
      (if c = 3 then true else dfsNext n hs fuel (c + 1) (hs (c + 1)) [hs (c + 1)] pts)
    else
      (nexts n pts z (inputOf (c + 1)) n).any fun y =>
        !(vis.contains y) &&
          dfsNext n hs fuel c y (y :: vis) ((z, inputOf (c + 1), y) :: pts)

/-- 5. The four held points. -/
def heldPtsNext (hs : ℕ → ℕ) : List (ℕ × Bool × ℕ) :=
  [(hs 0, false, hs 0), (hs 1, true, hs 1), (hs 2, false, hs 2), (hs 3, true, hs 3)]

/-- 6. The search without C over a given list of sorted lists of the other ways. -/
def searchFrom (n : ℕ) (rests : List (List ℕ)) : Bool :=
  rests.any fun rest =>
    countsOk (withTheFour rest) &&
      (feasibleNext n (heldPtsNext fun c => stateOf (withTheFour rest) (c % 4)) &&
        dfsNext n (fun c => stateOf (withTheFour rest) (c % 4)) (4 * 2 ^ n + 4) 0
          (stateOf (withTheFour rest) 0) [stateOf (withTheFour rest) 0]
          (heldPtsNext fun c => stateOf (withTheFour rest) (c % 4)))

/-- 6. The search without C. -/
def searchNext (n : ℕ) : Bool := searchFrom n (sortedLists (n - 4) 0)

/-- A point with its next state, as numbers. -/
def encodeNext {n : ℕ} (z : Fin n → Bool) (a : Bool) (y : Fin n → Bool) : ℕ × Bool × ℕ :=
  (code z, a, code y)

end APFSib.EightMarks
