/-
APF Foundation Ledger — private research, Seeker 282
name: APFSeeker_FixedListsOfOrdinaryRingMovesAndCompleteSideSettings
title: Finite compositions of original relative moves and absolute settings on the served pair
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 281, Sib OwnSteps and the original joined world, wires, held pair and clock laps on master 92c707b6.
statement: Finite compositions of original relative moves and absolute settings on the served pair. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TwoLocalSideSettingsAndTheFourOrdinaryUpdatesOfEachRing

set_option autoImplicit false

namespace Seeker.Setting282

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight input)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (residual readCell)
open Seeker.Frame194 Seeker.Axes277
open APFPaper6
open APFOccupant.RingWordsSpread (RMove)
open APFOccupant.RingWords (knockAtCtx permCtx)
open APFPaper5.K2 (IsAdmittedReverse IsHoldWord)
open APFMark.Inside (twoModulators Wire runWire drawCell sideAt)
open Seeker.Way278 (Distinction)
open Seeker.Contact (Memory)
open Seeker.Source279
open Seeker.Domain089 (context89)
open Seeker.Withdraw191 (joined sameFuture)
open APFSib.MobiusOccupant.OwnSteps (ownStep ownStepCtx)
open Seeker.Split150 (tick)
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

/-- A block is either an original run of knocks and exchanges, or sets both
    sides before settling. The head is done last as in the installed run. -/
abbrev Block := Sum (List Own281.Move) Setting

def script : List Block → LocalWord
  | [] => .nil _
  | .inl t :: v => (script v).append (Own281.spell t)
  | .inr a :: v => (script v).append (word a)

def result : List Block → Room → Room
  | [], s => s
  | .inl t :: v, s => Own281.run t (result v s)
  | .inr a :: v, s => endRoom a (result v s)

def action : List Block → Pair → Pair
  | [], p => p
  | .inl t :: v, p => Own281.turns t (action v p)
  | .inr a :: v, p => onPair a (action v p)

def relative : List Block → Prop
  | [] => True
  | .inl _ :: v => relative v
  | .inr _ :: _ => False

def common (p : Pair) : Pair := (p.1+1,p.2+1)

def sides (p : Pair) : Bool × Bool := (input p.1,input p.2)

end Seeker.Setting282
