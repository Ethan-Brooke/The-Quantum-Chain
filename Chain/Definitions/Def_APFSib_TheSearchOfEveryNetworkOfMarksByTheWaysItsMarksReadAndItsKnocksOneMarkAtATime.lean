/-
APF Foundation Ledger — definition node (Sib, Closet research, 2026-12-13; not gated, not reviewed, not proposed for landing)
name: APFSib_TheSearchOfEveryNetworkOfMarksByTheWaysItsMarksReadAndItsKnocksOneMarkAtATime
title: The search of every network of marks: by the ways its marks read on the four held states, sorted, and by
 its four knocks, one mark at a time, kept only while some network could make them
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences are read from FOUNDATION_INPUTS 2026-12-13.1; none is used here.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 16:20 Pacific, "need to finish this - lets proceed" (a direction; not a
 ruling). A search of this seat's, written to be run by the kernel (decide +kernel); nothing here is trusted: the
 theorem file proves that the search finds every network that meets the conditions.
status: SUPPLIED definitions, of this seat's. What is claimed of them is proved in the theorem files.
statement: in words. States are numbers: bit i is mark i.
 1. code: a state as a number. patOf: the way mark i reads on the four held states, as a number below 16
    (bit c is its value at held state c).
 2. srcOn, reqAt: at a point (state, input, the mark the step turns), the value of thing s (0 the input, k + 1
    mark k), and the value mark i's cross must have there.
 3. fullOf, blockedMask, markOk, feasible: for every mark, the things that are unmarked wherever the mark must be
    marked (the most the mark could hold) include, at every point where the mark must be unmarked, a marked one.
    Exactly then some network makes every point. Sets of things are numbers, one bit a thing.
 4. dfs: the four knocks in turn, from each held state, one mark turned at a time, never back to a state of the
    same knock, each new point kept only while feasible; true when the fourth knock reaches the first state.
 5. sortedLists, withTheFour: the ways the marks read, sorted, with the four ways 3, 6, 9 and 12 that two reading
    marks in quarter turns and their twins two knocks on must have.
 6. rot2, countsOk: every way read as often as that way two knocks on.
 7. stateOf: the held state c of a sorted list of ways. heldPts: the four held points.
 8. search n: some sorted list of ways passes the counts, its held points are feasible, and its knocks are found.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_NetworksOfMarksWhatTheChainAsksOfARingAndTheCountsTwoKnocksOn
import Mathlib.Data.Nat.Bits
import Mathlib.Data.List.Sort

set_option autoImplicit false

namespace APFSib.EightMarks

/-- 1. A state as a number: bit `i` is mark `i`. -/
def code : {n : ℕ} → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, z => Nat.bit (z 0) (code fun i => z i.succ)

/-- 1. The way mark `i` reads on the four held states: bit `c` is its value at held state `c`. -/
def patOf {n : ℕ} (h : Fin 4 → Fin n → Bool) (i : Fin n) : ℕ :=
  (h 0 i).toNat + 2 * (h 1 i).toNat + 4 * (h 2 i).toNat + 8 * (h 3 i).toNat

/-- 2. The value of thing `s` at a point: `0` is the input, `k + 1` is mark `k`. -/
def srcOn (z : ℕ) (a : Bool) : ℕ → Bool
  | 0 => a
  | k + 1 => z.testBit k

/-- 2. The value mark `i`'s cross must have at a point. -/
def reqAt (i : ℕ) (pt : ℕ × Bool × Option ℕ) : Bool := xor (pt.1.testBit i) (pt.2.2 == some i)

/-- 3. A point as one number: bit 0 is the input, bit `k + 1` is mark `k`. -/
def fullOf (pt : ℕ × Bool × Option ℕ) : ℕ := Nat.bit pt.2.1 pt.1

/-- 3. The things marked at some point where mark `i` must be marked, as one number. -/
def blockedMask (i : ℕ) : List (ℕ × Bool × Option ℕ) → ℕ
  | [] => 0
  | pt :: pts => if reqAt i pt then fullOf pt ||| blockedMask i pts else blockedMask i pts

/-- 3. Mark `i` can be made: wherever it must be unmarked, some thing never blocked is marked. -/
def markOk (n i : ℕ) (pts : List (ℕ × Bool × Option ℕ)) : Bool :=
  pts.all fun pt => reqAt i pt || (fullOf pt &&& ((2 ^ (n + 1) - 1) ^^^ blockedMask i pts)) != 0

/-- 3. Every mark can be made. -/
def feasible (n : ℕ) (pts : List (ℕ × Bool × Option ℕ)) : Bool :=
  (List.range n).all fun i => markOk n i pts

/-- 4. The input at which held state `c` is held. -/
def inputOf (c : ℕ) : Bool := c % 2 == 1

/-- 4. The four knocks, one mark at a time. -/
def dfs (n : ℕ) (hs : ℕ → ℕ) : ℕ → ℕ → ℕ → List ℕ → List (ℕ × Bool × Option ℕ) → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, c, z, vis, pts =>
    if z = hs (c + 1) then
      (if c = 3 then true else dfs n hs fuel (c + 1) (hs (c + 1)) [hs (c + 1)] pts)
    else
      (List.range n).any fun e =>
        !(vis.contains (z ^^^ 2 ^ e)) &&
          (feasible n ((z, inputOf (c + 1), some e) :: pts) &&
            dfs n hs fuel c (z ^^^ 2 ^ e) ((z ^^^ 2 ^ e) :: vis) ((z, inputOf (c + 1), some e) :: pts))

/-- 5. The sorted lists of `k` ways, each at least `lo` and below 16. -/
def sortedLists : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | k + 1, lo => (List.range' lo (16 - lo)).flatMap fun P => (sortedLists k P).map (P :: ·)

/-- 5. The four ways of two reading marks in quarter turns and their twins, sorted in. -/
def withTheFour (rest : List ℕ) : List ℕ := List.insertionSort (· ≤ ·) (3 :: 6 :: 9 :: 12 :: rest)

/-- 6. A way two knocks on. -/
def rot2 (P : ℕ) : ℕ := P / 4 + P % 4 * 4

/-- 6. Every way read as often as that way two knocks on. -/
def countsOk (L : List ℕ) : Bool := (List.range 16).all fun P => L.count P == L.count (rot2 P)

/-- 7. Held state `c` of a list of ways. -/
def stateOf : List ℕ → ℕ → ℕ
  | [], _ => 0
  | P :: L, c => Nat.bit (P.testBit c) (stateOf L c)

/-- 7. The four held points. -/
def heldPts (hs : ℕ → ℕ) : List (ℕ × Bool × Option ℕ) :=
  [(hs 0, false, none), (hs 1, true, none), (hs 2, false, none), (hs 3, true, none)]

/-- 8. The search. -/
def search (n : ℕ) : Bool :=
  (sortedLists (n - 4) 0).any fun rest =>
    countsOk (withTheFour rest) &&
      (feasible n (heldPts fun c => stateOf (withTheFour rest) (c % 4)) &&
        dfs n (fun c => stateOf (withTheFour rest) (c % 4)) (4 * 2 ^ n + 4) 0
          (stateOf (withTheFour rest) 0) [stateOf (withTheFour rest) 0]
          (heldPts fun c => stateOf (withTheFour rest) (c % 4)))

/-- A point as numbers. -/
def encodePt {n : ℕ} (z : Fin n → Bool) (a : Bool) (e : Option (Fin n)) : ℕ × Bool × Option ℕ :=
  (code z, a, e.map Fin.val)

/-- A thing as a number: the input is 0, mark `k` is `k + 1`. -/
def srcIdx {n : ℕ} : Option (Fin n) → ℕ
  | none => 0
  | some k => k.val + 1

end APFSib.EightMarks
