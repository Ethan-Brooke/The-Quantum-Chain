/-
APF Foundation Ledger — private research, Seeker 317
name: APFSeeker_TheTwoRawSignBanksAndTheirTwoSignedSumsAtOneReceiver
title: Two banks use the original sign cells or the two feedback outputs and two ports keep the signed entries
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 231 and 231A, 232, 233, 261, 307, Sib 626 and master 36ec144.
statement: Two banks use the original sign cells or the two feedback outputs and two ports keep the signed entries. The original world is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_original_served_receiver_checks_the_raw_joint_on_both_sides_of_the_double_knock
import Theorems.Thm_APFSeeker_one_launch_reaches_all_sixteen_sign_pairs_with_the_same_paid_key_union
import Theorems.Thm_APFSeeker_one_unchanged_serving_process_reaches_both_exchange_related_cuts_with_a_common_paid_separator
import Definitions.Def_APFSeeker_TheReversibleSwitchAtTheFiveOriginalJointFinishes
import Definitions.Def_APFSeeker_AdditionAndAMixedReadingOnTheRawFourCornerJoint

set_option autoImplicit false

namespace Seeker.Meet317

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

abbrev Local := Word Fr gTwo gTwo
abbrev Lead := Wire twoModulators.dims
abbrev Four := Fin 2 → Fin 2 → Expr

def slot (b : ℕ) (i j : Fin 2) : Fin 18 := ⟨(4*b + 2*i.val + j.val) % 18, by omega⟩

def layout (f : ℕ → Four) : Lead :=
  (fun _ => .cross .blank, fun k => f (k.val / 4) ⟨(k.val / 2) % 2, by omega⟩
    ⟨k.val % 2, by omega⟩)

def tap (b : ℕ) (i j : Fin 2) : Expr := .var (2 + (slot b i j).val)
def see (s : Room) (e : Expr) : Bool := value (drawCell twoModulators.dims s.2 e)

def runAt (f : Lead) (s : Room) : Room := (s.1,runWire twoModulators.dims f s.2)
def wireAt (f : Lead) : Local := Word.single (.marks (0,0) (.wire twoModulators f))

/-- Both arms come from literally the same input. A turned tap is the output
of the complete feedback wire on that ring, including the internal updates. -/
def leftTap (k : Bool) (i : Fin 2) : Expr :=
  if k then knockFirstWire.2 (if i = 0 then 4 else 8) else .var (if i = 0 then 6 else 10)

def rightTap (k : Bool) (j : Fin 2) : Expr :=
  if k then knockSecondWire.2 (if j = 0 then 13 else 17) else .var (if j = 0 then 15 else 19)

def arm (k : Bool) : Four := fun i j => eqSign (leftTap k i) (rightTap k j)
def fork (a b : Bool) : Lead :=
  layout (fun n => if n = 0 then arm a else if n = 1 then arm b else fun _ _ => .blank)

def rot (k : Bool) (A : JointM) : JointM := if k then twice A else A

/-- Each output uses two signs. The first bit detects +2 and the second detects −2.
Slots 0–7 carry the sum and 8–15 the difference. -/
def combine (n : ℕ) : Four := fun i j =>
  let a := tap 0 i j
  let b := tap 1 i j
  match n with
  | 0 => allOf a b
  | 1 => allOf (.cross a) (.cross b)
  | 2 => allOf a (.cross b)
  | 3 => allOf (.cross a) b
  | _ => .blank

def meet : Lead := layout combine

def asInt (p q : Bool) : ℤ := (if p then 2 else 0) - (if q then 2 else 0)

def port (s : Room) (d : Bool) : JointM := fun i j =>
  let n := if d then 2 else 0
  asInt (see s (tap n i j)) (see s (tap (n+1) i j))

def banks (a b : Bool) (s : Room) := runAt (fork a b) s
def output (a b : Bool) (s : Room) := runAt meet (banks a b s)

def limbs (s : Room) (b : ℕ) : JointM :=
  fun i j => if see s (tap b i j) then 1 else -1

def corners (s : Room) (k : Bool) : JointM :=
  fun i j => if see s (arm k i j) then 1 else -1

def valNum (z : Signs) : GaussianInt := ⟨signZ z.1,signZ z.2⟩

def minor (A : JointM) : ℤ := A 0 0 * A 1 1 - A 0 1 * A 1 0

open APFOccupant.TwoOccupants (Joint)

def block (A : JointM) : Joint := ⟨A 0 0,A 1 0,A 0 1,A 1 1⟩
def area (q : Joint) : ℤ := q.a*q.d-q.b*q.c

def squares (A : JointM) : ℤ :=
  A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2

end Seeker.Meet317
