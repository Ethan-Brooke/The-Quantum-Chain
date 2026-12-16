/-
APF Foundation Ledger — private research, Seeker 208
name: APFSeeker_TheTwoPositiveRingOffersBeforeTheCommonRereadOrRemake
title: Early mark loading two reversible positive tests and the three original ways through the shared flight
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Original OneWorld word rules, Seeker 138, 150, 173, 204, 205 and 207.
statement: Early mark loading two reversible positive tests and the three original ways through the shared flight. The physical application uses the supplied original receiver only. Each alternative is a separately offered word.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_OmittingOnlyTheMarkReadsOfAnOriginalWordAndProgrammingALiteralMemory

set_option autoImplicit false

namespace Seeker.Route208

open APFOne APFPaper1.Continuation APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Interface149 (eight)
open Seeker.Time185 Seeker.Frame194
open APFPaper6.TurnRule3 (Num4)
open APFSib.TwoModulators (halfTurnRenaming)
open Seeker.Mass206 Seeker.Clock200 Seeker.Flanks201 Seeker.Shared202 Seeker.Fixed204
open Seeker.Joint205
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickSecond madePairF gainPair)
open APFPaper6.TurnRule3 (V3)
open Seeker.Kept198 (word applyWire W runsWire)
open Seeker.Knock132 (after nativeWord)
open LawsOfForm
open Seeker.Mass207
open Seeker.Contact (Memory)

def isGrid : {g h : Ctx} → Fr g h → Bool
  | _, _, .grid _ _ => true
  | _, _, .marks _ _ => false
  | _, _, .knockBoth _ => false

def justGrid : {g h : Ctx} → Word Fr g h → Bool
  | _, _, .nil _ => true
  | _, _, .cons f w => isGrid f && justGrid w

def withMarks (m : Memory) (x : Room) : Room := (x.1,m)

def lead := reload.append send
def earlyLoad (a : Pair) := lead.append (word (loadPair a))

/-- The test chosen for phase one checks first-ring gate three. The other checks gate two. -/
def ask (s : Bool) := Tap150.test (if s then 3 else 4)
def pass (b : Option Bool) := (between b).append pairReads
def unguarded (a : Pair) (b : Option Bool) := (earlyLoad a).append (pass b)
def checked (a : Pair) (g : Bool) (b : Option Bool) :=
  ((earlyLoad a).append (ask g)).append (pass b)
def returning (a : Pair) (b : Option Bool) := (unguarded a b).append combine
def recording (a : Pair) (b : Option Bool) := (returning a b).append detect
def withKnocks (a : Pair) (b : Option Bool) := (bothWord (unguarded a b)).append combine

def permitted (a : Pair) (g : Bool) : Bool := eight a.1 (if g then 2 else 3)

def paidTask (C : NNReal) (hr : Respects C) (x : Room) : Prop :=
  ∀ p, src p → (⟨gTwo,alignTwo C hr p⟩ ∈ actualJointTwo C hr p) ∧ servedAt C hr p x

def returnedRun (C : NNReal) (hr : Respects C) (s : Bool) (a : Pair) (b : Option Bool) : Prop :=
  let x := prepared a source
  let y := prepared a (arrival b)
  let z := prepared a (finishAt (near b))
  Executes step (pass b) x y ∧ charged C s (unguarded a b) y sevenKeys 7 ∧
  Executes step combine y z ∧ charged C s (returning a b) z throughKeys 8 ∧
  x.2 = y.2 ∧ y.2 = z.2 ∧ paired z a ∧ paidTask C hr y ∧ paidTask C hr z ∧
  ((∃ v, Executes step detect z v) ↔ b = none) ∧
  ((∃ v, Executes step (recording a b) (launch s) v) ↔ b = none) ∧
  (b = none → z.1.1 outKey = false ∧ (prepared a registered).1.1 outKey = true ∧
    Executes step detect z (prepared a registered) ∧
    charged C s (recording a b) (prepared a registered) detectedKeys 9 ∧
    paidTask C hr (prepared a registered))

end Seeker.Route208
