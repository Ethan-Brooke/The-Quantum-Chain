/-
APF Foundation Ledger — private research, Seeker 318
name: APFSeeker_the_eight_cell_answers_of_the_last_wire_are_exactly_the_signed_entries_it_keeps
title: Each output sign is the requested positive or negative entry of the kept first column
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 152 and 235, Seeker 317, Sib 546 and 626, master f40a662.
statement: Each output sign is the requested positive or negative entry of the kept first column. The original B06 world is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheAdmittedChoicesOfWhichJointInformationToKeepAfterTheTwoPortExperiment

set_option autoImplicit false

namespace Seeker.Close318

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
open Seeker.Self232
open Seeker.Keep233
open APFMark.Inside (signZ drawCell knockFirstWire knockSecondWire)
open Seeker.Test231
open Seeker.Meet317 Seeker.Loss318

theorem readPin (k : Keep) (s : Room) (d : Bool) (i : Fin 2) (n : Bool) :
    bit (storeAt k s) (pin d i n) = see s (gate k d i n) := by
  cases d <;> cases n <;> fin_cases i <;> rfl

theorem signTest (k : Keep) (s : Room) (d : Bool) (i : Fin 2) (n : Bool) :
    bit (storeAt k s) (pin d i n) =
      (k d && decide (port s d i 0 = if n then -2 else 2)) := by
  rw [readPin]
  let a : ℕ := if d then 2 else 0
  change see s (if k d then (if n then allOf (tap (a+1) i 0) (.cross (tap a i 0))
    else allOf (tap a i 0) (.cross (tap (a+1) i 0))) else .blank) =
    (k d && decide (asInt (see s (tap a i 0)) (see s (tap (a+1) i 0)) = if n then -2 else 2))
  cases k d
  · rfl
  cases n <;> simp only [if_true, Bool.false_eq_true, if_false, Meet317.both, Meet317.invert]
    <;> cases see s (tap a i 0) <;> cases see s (tap (a+1) i 0) <;> decide

theorem twoSigns : ∀ a b c d : Bool,
    (decide (asInt a b = 2) = decide (asInt c d = 2)) →
    (decide (asInt a b = -2) = decide (asInt c d = -2)) → asInt a b = asInt c d := by
  decide

end Seeker.Close318
