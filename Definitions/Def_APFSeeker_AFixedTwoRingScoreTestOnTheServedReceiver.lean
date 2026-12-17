/-
APF Foundation Ledger — private research, Seeker 222
name: APFSeeker_AFixedTwoRingScoreTestOnTheServedReceiver
title: One fixed mark wire compares both held numbers on the served receiver
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, Knock132, Sib 546 and 548, original B06 marks.
statement: One fixed mark wire compares both held numbers on the served receiver. Two held factors of one room. No independent owner identification.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_settled_service_realizes_the_counted_quarter_turn_for_three_addresses
import Definitions.Def_APFSib_TheJointOfTwoOccupantsAsRecord152CountsItPairByPairEachMembersKnockTheProductReadingAndTheScore

set_option autoImplicit false

namespace Seeker.Sheet222

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89)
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

def num (m : Memory) := numN (tallyN (family89 m))

def joint (m : Memory) : JointM := pairM (num m 0) (num m 1)

def ref : JointM := !![1,-1;1,1]

def eqSign (x y : Expr) : Expr :=
  .beside (.cross (.beside x y)) (.cross (.beside (.cross x) (.cross y)))

/-- When the second ring's signs agree compare its real sign to the
first imaginary sign. Otherwise compare it to the first real sign. -/
def ask : Expr :=
  let p := eqSign (.var 15) (.var 19)
  .beside (.cross (.beside (.cross p) (.cross (eqSign (.var 10) (.var 15)))))
    (.cross (.beside p (.cross (eqSign (.var 6) (.var 15)))))

def watch : Wire twoModulators.dims :=
  (fun _ => ask,fun k => .var (2 + k.val))

def scan : Word Fr gTwo gTwo :=
  Word.cons (.marks (0,0) (.wire twoModulators watch))
    (Word.single (.marks (0,0) (.read twoModulators 0)))

def seen (s : Room) : Room := (s.1,runWire twoModulators.dims watch s.2)

def history (k : Fin 2) := (wholeWord k).append scan

end Seeker.Sheet222
