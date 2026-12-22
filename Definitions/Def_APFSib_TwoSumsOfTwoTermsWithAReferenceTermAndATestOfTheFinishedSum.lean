/-
name: APFSib_TwoSumsOfTwoTermsWithAReferenceTermAndATestOfTheFinishedSum
title: Two sums of two terms with a reference term, and a test of the finished sum
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research, the packets of 21 December (MSG Sib 641 to 651), 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. term, forkTwo: one term, and the taps that turn the first member again or the second.
 2. allLive, ask: the test that all four entries of the finished sum are live. sumRoom, asked, offer: the words.
 3. turned: the pair with the second term's member turned.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_original_serving_trial_retains_both_signed_ports_and_distinguishes_the_two_controls

set_option autoImplicit false

namespace APFSib.TwoSums

open LawsOfForm APFPaper1.Continuation APFOne

open APFMark.Inside (Wire twoModulators runWire signZ knockFirstWire knockSecondWire)

open APFOne.OccupiedFlight (charge)

open APFOccupant.AnyRings APFOccupant.RingWords

open Seeker.Domain089 (context89 afterService89 serveThenSettle89)

open Seeker.Dispatch (Room keys)

open APFPaper5.K1.SideAndRing (held)

open APFOne.TurnWriter

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Derivation (sameWord)

open Seeker.Pair083 (named83)

open APFSib.JointSheets Seeker.Knock132 Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Test231

open Seeker.Meet317

/-- One term: the pair with the first member turned or not, and the second turned or not. -/
def term (a b : Bool) : Four := fun i j => eqSign (leftTap a i) (rightTap b j)

/-- The reference term has A turned. The other term turns A again (`false`) or B (`true`). -/
def forkTwo (o : Bool) : Lead :=
  layout (fun n => if n = 0 then term true false else if n = 1 then term (!o) o else fun _ _ => .blank)

/-- All four entries of the finished sum are live. Only the sum's own eight cells are looked at. -/
def allLive : Expr :=
  allOf (allOf (presentAt 0 0 0) (presentAt 0 0 1)) (allOf (presentAt 0 1 0) (presentAt 0 1 1))

def ask : Lead :=
  (fun _ => .cross .blank, fun j =>
    if j = 16 then allLive else if j = 17 then .cross allLive else .var (2 + j.val))

def sumRoom (o : Bool) (s : Room) : Room := runAt meet (runAt (forkTwo o) s)

def asked (o : Bool) (s : Room) : Room := runAt ask (sumRoom o s)

def offer (w : Local) (o : Bool) : Local :=
  ((w.append (wireAt (forkTwo o))).append (wireAt meet)).append (wireAt ask)

/-- The pair with the second term's member turned. -/
def turned (o : Bool) (A : JointM) : JointM := if o then knockSecond A else knockFirst A

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

end APFSib.TwoSums
