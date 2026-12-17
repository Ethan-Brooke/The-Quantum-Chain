/-
APF Foundation Ledger — definition node (Sib, 2026-12-15; not gated, not reviewed)
name: APFSib_TheNarrowerSearchOnMasksTheFourHeldVectorsEachMarksOptionsTheHalfTurnArrivalAndTheSurvivors
title: The narrower search on masks: the four held vectors, each mark's options, the half turn, arrival and the
 survivors
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed).
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-15 05:02 Pacific: "Yes", to "Do records 201 and 205 apply at every rest the ring
 keeps, or only at the four held states the knock goes round?" (read as: at every rest; relayed to the builder, to
 be confirmed to him before numbering). Seeker 195, section 4, gives the narrower search: the four labelled held
 vectors, alternating drive, S and arrival, without E4's intermediate vectors. This file writes that search so the
 kernel can run it; the sibling theorem file proves it misses nothing.
status: SUPPLIED definitions; no claim.
statement: in words. Masks are the eight-marks search's (row 1534): bit 0 is the input, bit k + 1 is mark k
 (maskOf, mapMask, fullOf, code).
 1. heldCodes: E4's four held states as numbers, bit k mark k: 148, 100, 73, 138 (held state c at input c odd).
 2. fixedOk i m: a cross with mask m at mark i makes mark i what the four held states have it, each at its input.
 3. optsAt i: the masks below 512 that do; opts0, opts1, opts2 and opts6: the lists for marks 0, 1, 2 and 6, written
    out (the theorem file shows they are optsAt's).
 4. sl: the half turn S as a list, 0 to 4, 1 to 5, 2 to 3, 3 to 2, 4 to 0, 5 to 1, 6 to 7, 7 to 6.
 5. assemble m0 m1 m2 m6: the eight masks of a drawing the half turn keeps, from marks 0, 1, 2 and 6.
 6. popc m: how many of the nine things a mask crosses over.
 7. maskStep M a s: the step on numbers: every mark turned to its cross at once.
 8. arrB M a fuel s t: does the step at input a take s to t? True on arrival; false where s rests or the step goes
    back and forth between two numbers, neither t; otherwise one step on, fuel one less.
 9. arrivesAll M: each knock arrives: from held state c, at the input of c + 1, at held state c + 1, fuel 256.
 10. candidates: every assemble from the four lists with at most eight things crossed over by marks 0, 1, 2 and 6
     (so at most sixteen in all) whose partner masks also make the held states; survivors: those where each knock
     arrives.
 11. rivalMasks: the rival's eight masks.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheRivalAtSixteenConnectionsItsFifthRestTheSignTurnAndRecords201And205ReadAtEveryRest
import Definitions.Def_APFSib_TheSearchOfEveryEightMarkNetworkOfCrossesOverAtMostTwoThingsWithTheHalfTurnForE4

set_option autoImplicit false

namespace APFSib.FifthRest

open APFSib.EightMarks

/-- 1. E4's four held states as numbers. -/
def heldCodes : List ℕ := [148, 100, 73, 138]

/-- 2. Mask `m` at mark `i` makes mark `i` what the four held states have it, each at its input. -/
def fixedOk (i m : ℕ) : Bool :=
  (List.range 4).all fun c =>
    ((fullOf (heldCodes.getD c 0, decide (c % 2 = 1), none) &&& m) == 0) == (heldCodes.getD c 0).testBit i

/-- 3. The masks below 512 that do. -/
def optsAt (i : ℕ) : List ℕ := (List.range 512).filter (fixedOk i)

/-- 3. Mark 0's. -/
def opts0 : List ℕ :=
  [9, 12, 13, 33, 37, 41, 44, 45, 73, 76, 77, 97, 100, 101, 105, 108, 109, 257, 261, 264, 265, 268, 269, 289,
    293, 296, 297, 300, 301, 320, 321, 324, 325, 328, 329, 332, 333, 352, 353, 356, 357, 360, 361, 364, 365]

/-- 3. Mark 1's. -/
def opts1 : List ℕ := [10, 42, 74, 98, 106, 136, 138, 160, 162, 168, 170, 200, 202, 224, 226, 232, 234]

/-- 3. Mark 2's. -/
def opts2 : List ℕ := [6, 16, 18, 20, 22]

/-- 3. Mark 6's. -/
def opts6 : List ℕ := [36, 256, 260, 288, 292]

/-- 4. The half turn S as a list. -/
def sl : List ℕ := [4, 5, 3, 2, 0, 1, 7, 6]

/-- 5. The eight masks of a drawing the half turn keeps, from marks 0, 1, 2 and 6. -/
def assemble (m0 m1 m2 m6 : ℕ) : List ℕ :=
  [m0, m1, m2, mapMask sl m2, mapMask sl m0, mapMask sl m1, m6, mapMask sl m6]

/-- 6. How many of the nine things a mask crosses over. -/
def popc (m : ℕ) : ℕ := ((Finset.range 9).filter fun j => m.testBit j = true).card

/-- 7. The step on numbers. -/
def maskStep (M : List ℕ) (a : Bool) (s : ℕ) : ℕ :=
  code fun i : Fin 8 => ((fullOf (s, a, none) &&& M.getD i 0) == 0)

/-- 8. Does the step at input `a` take `s` to `t`? -/
def arrB (M : List ℕ) (a : Bool) : ℕ → ℕ → ℕ → Bool
  | 0, s, t => s == t
  | f + 1, s, t =>
    if s == t then true
    else if maskStep M a s == t then true
    else if maskStep M a s == s then false
    else if maskStep M a (maskStep M a s) == s then false
    else arrB M a f (maskStep M a s) t

/-- 9. Each knock arrives. -/
def arrivesAll (M : List ℕ) : Bool :=
  (List.range 4).all fun c =>
    arrB M (decide ((c + 1) % 2 = 1)) 256 (heldCodes.getD c 0) (heldCodes.getD ((c + 1) % 4) 0)

/-- 10. The candidates. -/
def candidates : List (List ℕ) :=
  opts0.flatMap fun m0 => opts1.flatMap fun m1 => opts2.flatMap fun m2 => opts6.filterMap fun m6 =>
    if decide (popc m0 + popc m1 + popc m2 + popc m6 ≤ 8) && fixedOk 4 (mapMask sl m0) &&
        fixedOk 5 (mapMask sl m1) && fixedOk 3 (mapMask sl m2) && fixedOk 7 (mapMask sl m6) then
      some (assemble m0 m1 m2 m6)
    else none

/-- 10. The survivors. -/
def survivors : List (List ℕ) := candidates.filter arrivesAll

/-- 11. The rival's eight masks. -/
def rivalMasks : List ℕ := [257, 10, 18, 40, 129, 48, 36, 66]

end APFSib.FifthRest
