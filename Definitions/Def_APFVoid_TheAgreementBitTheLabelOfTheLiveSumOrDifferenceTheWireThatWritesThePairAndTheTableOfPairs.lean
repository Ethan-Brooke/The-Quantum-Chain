/-
name: APFVoid_TheAgreementBitTheLabelOfTheLiveSumOrDifferenceTheWireThatWritesThePairAndTheTableOfPairs
title: The agreement bit, the label of the live sum or difference, the wire that writes the pair, and the table of pairs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316 with only the setting supplied, Closet 0d064b7f0, void/setting-only-316, 22 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. coord: whether two neighbouring entries agree along the coordinate member. phase: which of the sum and the difference is live there.
 2. answer, family: the pair of labels, read off a bank, and as a function of the starting signs.
 3. mux, whichCoord, whichPhase, memberBit, writePair, record: the expressions, the wire that writes the pair, and the state it leaves.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheWordOfTheTrialTheTwoLabelsPutOnTheTwoBanksAndTheSignedSumOfFourWeights
import Theorems.Thm_APFVoid_each_open_pair_of_labels_is_latched_and_read_back_twice_inside_the_original_whole_bill_and_every_weighting_of_the_open_pairs_scores_two

set_option autoImplicit false

namespace Astra.SettingOnly316

open APFOne APFPaper1.Continuation LawsOfForm

open Seeker.Dispatch (Room keys)

open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132

open Seeker.Meet317 (Local Lead wireAt runAt see)

open Astra.RawCrossed316

/-- Compare adjacent components of the 00 block along the coordinate member.
    The other member's sign occurs twice and cancels from this comparison. -/
def coord {T : Type} (same : T → T → T) (f : Bank T) (right : Bool) :=
  same (f false false false false) (f false false right (!right))

/-- Test one component of the actual raw sum/difference. At real-real the
    quarter turn negates the incoming imaginary component, so equal inputs
    give a live difference (phase 1) and unequal ones give a live sum. -/
def phase {T : Type} (same : T → T → T) (f : Bank T) (right b : Bool) :=
  if right then same (f b false false false) (f b true false true)
  else same (f false b false false) (f true b true false)

def sameBit (x y : Bool) := decide (x = y)

def answer (f : Bank Bool) (r : Bool) : Bool × Bool :=
  let b := coord sameBit f r
  (phase sameBit f r b, b)

def mux (key yes no : Expr) : Expr :=
  .beside (Seeker.Test231.allOf key yes) (Seeker.Test231.allOf (.cross key) no)

def whichCoord (r : Bool) := coord eqSign taps r

def whichPhase (r : Bool) :=
  mux (whichCoord r) (phase eqSign taps r true) (phase eqSign taps r false)

def memberBit (r m : Bool) (ab : Bool × Bool) := if m = r then ab.1 else ab.2

/-- The only instrument input is the assignment of Y to a member.
    Use the same four pointer addresses as the guarded 316 read. -/
def writePair (r : Bool) : Lead :=
  let left := if r then whichCoord r else whichPhase r
  let right := if r then whichPhase r else whichCoord r
  (fun _ => .cross .blank,fun j =>
    if j.val = 0 then .cross left else if j.val = 1 then left
    else if j.val = 9 then .cross right else if j.val = 10 then right else .blank)

def record (s : Room) (r : Bool) := runAt (writePair r) s

def family (p q : Signs) (k on r : Bool) :=
  let f := seed k p q
  answer (if on then meeting Bool.not f else f) r

end Astra.SettingOnly316
