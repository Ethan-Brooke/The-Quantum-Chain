/-
APF Foundation Ledger — private research, Seeker 184
name: APFSeeker_ThePossibleWiringsAtEachStepOfAFourKnockRun
title: All possible binary-input crosses after each full update of a ring
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib rows 1527, 1528, 1534 and 1559. The search keeps a list of possible masks for each mark.
statement: Branch on the complete next state, filtering each list to the masks giving that value. At a completed cycle check all surviving drawings for E4 or a single sorted exception. No condition is placed on how many marks change in an update.
-/
import Definitions.Def_APFSib_TheSearchOfEveryEightMarkNetworkOfCrossesOverAtMostTwoThingsWithTheHalfTurnForE4
import Definitions.Def_APFSib_TheSearchOfEveryNetworkOfMarksByTheWaysItsMarksReadAndItsKnocksAsRunsEachStepToAnyNextStateThePointsAllow

set_option autoImplicit false

namespace Seeker.Force184
open APFSib.EightMarks

def response (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | m :: W => Nat.bit ((x &&& m) == 0) (response x W)

def parts (x : ℕ) (ms : List ℕ) : List (Bool × List ℕ) :=
  [false,true].filterMap fun b =>
    let ys := ms.filter fun m => ((x &&& m) == 0) == b
    if ys.isEmpty then none else some (b,ys)

def branches (x : ℕ) : List (List ℕ) → List (ℕ × List (List ℕ))
  | [] => [(0,[])]
  | ms :: Os =>
    let rest := branches x Os
    (parts x ms).flatMap fun head => rest.map fun tail =>
      (Nat.bit head.1 tail.1,head.2 :: tail.2)

def exception : List ℕ := [33,258,272,129,66,24,20,10]

def allowed (L W : List ℕ) : Bool :=
  !(hasHalfTurn L W) || isE4 L W || (L == [1,2,3,4,6,8,9,12] && W == exception)

def walk (L : List ℕ) (hs : ℕ → ℕ) :
    ℕ → ℕ → ℕ → List ℕ → List (List ℕ) → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, c, z, vis, Os =>
    if z = hs (c + 1) then
      (if c = 3 then (leafOk.choices' Os).all (allowed L)
       else walk L hs fuel (c + 1) (hs (c + 1)) [hs (c + 1)] Os)
    else
      (branches (Nat.bit (inputOf (c+1)) z) Os).all fun yz =>
        vis.contains yz.1 || walk L hs fuel c yz.1 (yz.1 :: vis) yz.2

def test (rest : List ℕ) : Bool :=
  let L := withTheFour rest
  let hs := fun c : ℕ => stateOf L (c % 4)
  let pts := heldPts hs
  !(countsOk L) || !(feasible 8 pts) ||
    walk L hs (4 * 2 ^ 8 + 4) 0 (hs 0) [hs 0] ((List.range 8).map fun i => crossMasks 8 i pts)

def check : Bool := (sortedLists 4 0).all test

def exactlyFour {n : ℕ} (w : Net n) (h : Fin 4 → Fin n → Bool) : Prop :=
  ∀ (a : Bool) (z : Fin n → Bool), step w a z = z → ∃ c, a = inputAt c ∧ z = h c

end Seeker.Force184
