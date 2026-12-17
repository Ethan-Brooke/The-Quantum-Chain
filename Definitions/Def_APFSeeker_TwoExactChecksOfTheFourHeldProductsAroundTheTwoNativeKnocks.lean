/-
APF Foundation Ledger — private research, Seeker 231
name: APFSeeker_TwoExactChecksOfTheFourHeldProductsAroundTheTwoNativeKnocks
title: Two fixed native comparisons of the four raw pair entries with both ring knocks in between
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 565, JointSheets, Seeker 132, 222 and 230A.
statement: Two fixed native comparisons of the four raw pair entries with both ring knocks in between.
note: Private research. Supplied receiver where applicable. No general selection of the physical reading or count change.
-/
import Theorems.Thm_APFSeeker_one_paid_test_separates_the_two_native_knocks_on_the_original_served_trial

set_option autoImplicit false

namespace Seeker.Test231

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)

open APFSib.JointSheets Seeker.Knock132

open Seeker.Sheet222

def allOf (p q : Expr) : Expr := .cross (.beside (.cross p) (.cross q))

/-- True for the proposed integer product of the two signs. Non-signs always fail. -/
def entry (v : ℤ) (a b : Expr) : Expr :=
  if v = 1 then eqSign a b else if v = -1 then .cross (eqSign a b) else .blank

def offer (A : JointM) : Expr :=
  allOf
    (allOf (entry (A 0 0) (.var 6) (.var 15)) (entry (A 0 1) (.var 6) (.var 19)))
    (allOf (entry (A 1 0) (.var 10) (.var 15)) (entry (A 1 1) (.var 10) (.var 19)))

def testWire (A : JointM) : Wire twoModulators.dims :=
  (fun _ => offer A,fun k => .var (2 + k.val))

def testWord (A : JointM) : Word Fr gTwo gTwo :=
  Word.cons (.marks (0,0) (.wire twoModulators (testWire A)))
    (Word.single (.marks (0,0) (.read twoModulators 0)))

def checked (A : JointM) (s : Room) : Room :=
  (s.1,runWire twoModulators.dims (testWire A) s.2)

def startCheck (A : JointM) := serveThenSettle89.append (testWord A)
def one (A : JointM) := (startCheck A).append (nativeWord 1)
def both (A : JointM) := (one A).append (nativeWord 0)
def compareWord (A B : JointM) := (both A).append (testWord B)

def middle (A : JointM) (s : Room) := after 1 (checked A s)
def turned (A : JointM) (s : Room) := after 0 (middle A s)
def finish (A B : JointM) (s : Room) := checked B (turned A s)

def twice (A : JointM) := knockFirst (knockSecond A)

end Seeker.Test231
