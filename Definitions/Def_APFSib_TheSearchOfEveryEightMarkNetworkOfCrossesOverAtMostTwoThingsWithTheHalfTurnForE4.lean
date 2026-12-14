/-
APF Foundation Ledger — definition node (Sib, Closet research, 2026-12-13; not gated, not reviewed, not proposed for landing)
name: APFSib_TheSearchOfEveryEightMarkNetworkOfCrossesOverAtMostTwoThingsWithTheHalfTurnForE4
title: The search of every network of crosses over at most two things that meets A, B, Q, C and the half turn,
 checking each against E4
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences are read from FOUNDATION_INPUTS 2026-12-13.1; none is used here.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 17:17 Pacific, "add to lean...derive the twins from the calculus..." (a
 direction; not a ruling), on Sib 424's finding by SAT that E4 is the only eight with crosses over two things.
status: SUPPLIED definitions, of this seat's. What is claimed of them is proved in the theorem file.
statement: in words. Sets of things are numbers: bit 0 the input, bit k + 1 mark k.
 1. maskOf: a set of things as a number. pairMask: the number of at most two things (n + 1 stands for none).
 2. crossMasks: the crosses over at most two things that make every point for mark i, each listed once.
    feasible2: every mark has one.
 3. mapMask: a set of things renamed by a list of marks.
 4. choices: every way to pick one entry from each list, no entry twice.
 5. hasHalfTurn: some renaming that takes each mark to one reading its way two knocks on keeps the wiring.
 6. e4Masks, e4Ways: E4's wiring as numbers, and the ways its marks read. isE4: some renaming that takes each mark
    to an E4 mark of its way (or of its way two knocks on) carries the wiring to E4's.
 7. leafOk: every wiring of crosses over at most two things that makes every point either lacks the half turn or is
    E4.
 8. dfsAll: the four knocks, one mark at a time, as in dfs, each new point kept only while feasible and feasible2;
    true when every way through ends in leafOk.
 9. searchE4 n: for every sorted list of ways that passes the counts and whose held points are feasible, dfsAll.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheSearchOfEveryNetworkOfMarksByTheWaysItsMarksReadAndItsKnocksOneMarkAtATime

set_option autoImplicit false

namespace APFSib.EightMarks

/-- 1. A set of things as a number. -/
def maskOf {n : ℕ} (S : Finset (Option (Fin n))) : ℕ := S.fold (· ||| ·) 0 fun s => 2 ^ srcIdx s

/-- 1. The number of at most two things; `n + 1` stands for none. -/
def pairMask (n s t : ℕ) : ℕ := (if s = n + 1 then 0 else 2 ^ s) ||| (if t = n + 1 then 0 else 2 ^ t)

/-- 2. The crosses over at most two things that make every point for mark `i`. -/
def crossMasks (n i : ℕ) (pts : List (ℕ × Bool × Option ℕ)) : List ℕ :=
  (0 :: (List.range (n + 1)).flatMap fun s => (List.range' (s + 1) (n + 1 - s)).map fun t => pairMask n s t).filter
    fun m => pts.all fun pt => ((fullOf pt &&& m) == 0) == reqAt i pt

/-- 2. Every mark has some cross over at most two things that makes every point. -/
def feasible2 (n : ℕ) (pts : List (ℕ × Bool × Option ℕ)) : Bool :=
  (List.range n).all fun i => !(crossMasks n i pts).isEmpty

/-- 3. A set of things renamed: mark `k` goes to mark `σ[k]`. -/
def mapMask (σ : List ℕ) (m : ℕ) : ℕ :=
  (if m.testBit 0 then 2 ^ 0 else 0) |||
    ((List.range σ.length).foldr (fun k acc => (if m.testBit (k + 1) then 2 ^ (σ.getD k 0 + 1) else 0) ||| acc) 0)

/-- 4. Every way to pick one entry from each list, no entry twice. -/
def choices : List (List ℕ) → List (List ℕ)
  | [] => [[]]
  | opts :: rest => (choices rest).flatMap fun tail => (opts.filter fun j => !(tail.contains j)).map (· :: tail)

/-- 5. Some renaming taking each mark to one reading its way two knocks on keeps the wiring. -/
def hasHalfTurn (L : List ℕ) (W : List ℕ) : Bool :=
  (choices (L.map fun P => (List.range L.length).filter fun j => L.getD j 0 == rot2 P)).any fun σ =>
    (List.range L.length).all fun i => W.getD (σ.getD i 0) 0 == mapMask σ (W.getD i 0)

/-- 6. E4's wiring as numbers (mark k is bit k + 1, the input bit 0), and the ways its marks read. -/
def e4Masks : List ℕ := [2 ^ 0 ||| 2 ^ 8, 2 ^ 1 ||| 2 ^ 3, 2 ^ 1 ||| 2 ^ 4, 2 ^ 3 ||| 2 ^ 5,
  2 ^ 0 ||| 2 ^ 7, 2 ^ 5 ||| 2 ^ 4, 2 ^ 2 ||| 2 ^ 8, 2 ^ 7 ||| 2 ^ 6]

/-- 6. The ways E4's marks read on its held states. -/
def e4Ways : List ℕ := [4, 8, 3, 12, 1, 2, 6, 9]

/-- 6. Some renaming taking each mark to an E4 mark of its way (or of its way two knocks on) carries the wiring to
E4's. -/
def isE4 (L : List ℕ) (W : List ℕ) : Bool :=
  [e4Ways, e4Ways.map rot2].any fun base =>
    (choices (L.map fun P => (List.range 8).filter fun j => base.getD j 0 == P)).any fun τ =>
      (List.range 8).all fun i => mapMask τ (W.getD i 0) == e4Masks.getD (τ.getD i 0) 0

/-- 7. Every wiring of crosses over at most two things that makes every point lacks the half turn or is E4. -/
def leafOk (n : ℕ) (L : List ℕ) (pts : List (ℕ × Bool × Option ℕ)) : Bool :=
  (choices' ((List.range n).map fun i => crossMasks n i pts)).all fun W => !(hasHalfTurn L W) || isE4 L W
where
  /-- every way to pick one entry from each list -/
  choices' : List (List ℕ) → List (List ℕ)
    | [] => [[]]
    | opts :: rest => (choices' rest).flatMap fun tail => opts.map (· :: tail)

/-- 8. The four knocks, one mark at a time: true when every way through ends in leafOk. -/
def dfsAll (n : ℕ) (L : List ℕ) (hs : ℕ → ℕ) : ℕ → ℕ → ℕ → List ℕ → List (ℕ × Bool × Option ℕ) → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, c, z, vis, pts =>
    if z = hs (c + 1) then
      (if c = 3 then leafOk n L pts else dfsAll n L hs fuel (c + 1) (hs (c + 1)) [hs (c + 1)] pts)
    else
      (List.range n).all fun e =>
        vis.contains (z ^^^ 2 ^ e) ||
          (!(feasible n ((z, inputOf (c + 1), some e) :: pts) && feasible2 n ((z, inputOf (c + 1), some e) :: pts)) ||
            dfsAll n L hs fuel c (z ^^^ 2 ^ e) ((z ^^^ 2 ^ e) :: vis) ((z, inputOf (c + 1), some e) :: pts))

/-- 9. The search: every candidate list of ways passes. -/
def searchE4Body (n : ℕ) (rest : List ℕ) : Bool :=
  !(countsOk (withTheFour rest)) ||
    (!(feasible n (heldPts fun c => stateOf (withTheFour rest) (c % 4))) ||
      dfsAll n (withTheFour rest) (fun c => stateOf (withTheFour rest) (c % 4)) (4 * 2 ^ n + 4) 0
        (stateOf (withTheFour rest) 0) [stateOf (withTheFour rest) 0]
        (heldPts fun c => stateOf (withTheFour rest) (c % 4)))

/-- 9. The search. -/
def searchE4 (n : ℕ) : Bool := (sortedLists (n - 4) 0).all (searchE4Body n)

end APFSib.EightMarks
