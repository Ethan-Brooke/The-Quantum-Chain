/-
APF Foundation Ledger — private research, Seeker 184
name: APFSeeker_TheTwoPartsOfTheEightMarkBranchAtTheSecondUpdate
title: Two parts of the most populated check after two ordinary updates
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The held columns and the candidate lists from the full synchronous check.
statement: The iterator starts at 69. Its first update either repeats 69 or goes to 68. Partition all second steps from 68 by the second bit for two smaller kernel reductions.
-/
import Definitions.Def_APFSeeker_ThePossibleWiringsAtEachStepOfAFourKnockRun

set_option autoImplicit false

namespace Seeker.Force184
open APFSib.EightMarks

def columns : List ℕ := withTheFour [1,2,4,8]
def states (c : ℕ) := stateOf columns (c % 4)
def initial := (List.range 8).map fun i => crossMasks 8 i (heldPts states)
def firstSteps := branches (Nat.bit true 69) initial

def piece (b : Bool) : Bool :=
  firstSteps.all fun p =>
    p.1 == 69 ||
    (branches (Nat.bit true 68) p.2).all fun yz =>
      !(yz.1.testBit 1 == b) || ([68,69].contains yz.1 ||
        walk columns states 1026 0 yz.1 (yz.1 :: [68,69]) yz.2)

def remaining (xs : List ℕ) : Bool := xs == [1,2,4,8] || test xs

end Seeker.Force184
