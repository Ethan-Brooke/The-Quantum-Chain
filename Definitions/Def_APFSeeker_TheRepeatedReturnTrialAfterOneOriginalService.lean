/-
APF Foundation Ledger — tree candidate, 2026-12-10
name: APFSeeker_TheRepeatedReturnTrialAfterOneOriginalService
title: Finite traces of the same two actions after one original service
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 37 Supplement v0.17, Seeker 111A item 3, original APFOne fragments.
status: Original supplied world, two instrumented depths, fixed pair of positive actions.
statement: The middle and intervening flights are identical. No reset occurs between pairs. A list records the actual events before the last pair, and the last pair restores the listed reading.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheRepeatedPairOfMarkReadAndHomeWriteOnTheOriginalGrid

set_option autoImplicit false
open LawsOfForm APFMark.Inside APFPaper1.Continuation APFPaper6
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.CornerScalar (state)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord zeroGain flatFinish)
open Seeker.Service097 (LocalWord)
open Seeker.Lineage091 (flightWord91 move91)
open Seeker.Orbit101 (room101)
open Seeker.Order102 (previous102)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)

namespace Seeker.Offer115

/-- Agreement at an encounter. All cells except the control are retained literally. -/
def atPair (b : Bool) (y s : Room) : Prop :=
  s.1 = (first b y).1 ∧ s.2.2 = y.2.2 ∧ s.2.1 1 = y.2.1 1 ∧ value (s.2.1 0) = !b

def afterPair (a d : Bool) (s : Room) :=
  act (gate d) (advance (act (gate a) s))

def pairWord (a d : Bool) : LocalWord :=
  .cons (gate a) (stride.append (Word.single (gate d)))

/-- The same two alternatives at every encounter. No instruction or new
memory is inserted between the second gate and the intervening flight. -/
def train : List (Bool × Bool) → LocalWord
  | [] => .nil _
  | (a,d) :: rest => (pairWord a d).append (stride.append (train rest))

def chain (b : Bool) (events : List (Bool × Bool)) (a d : Bool) : LocalWord :=
  sameWord.val.2.append ((outward b).append ((train events).append (back a d)))

end Seeker.Offer115
