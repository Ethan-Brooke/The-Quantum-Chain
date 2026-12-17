/-
APF Foundation Ledger — private research, Seeker 223
name: APFSeeker_TwoRegisteredHomesAndAChosenCompensatedTurn
title: A registered home and a separately chosen ring compensation on one receiver
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, 146 registration, 222 sign test, TwoG and JointSheets.
statement: A registered home and a separately chosen ring compensation on one receiver. The compensation is a chosen word.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_one_paid_test_separates_the_two_native_knocks_on_the_original_served_trial
import Theorems.Thm_APFSeeker_the_source_join_statements_for_registered_local_actions
import Definitions.Def_APFTwoG_TwoWaysAtAPlaceOnTheTwoGaussianNumber

set_option autoImplicit false

namespace Seeker.Homes223

open LawsOfForm APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFMark.Inside (twoModulators sideAt)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open APFPaper6.TwoWaysGrid (pairF JField)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.TwoHomes145 (remote)
open Seeker.Split146 (whereAt endpoint spent)
open Seeker.Knock132 (afterMem nativeWord after)
open Seeker.Domain089 (context89)
open APFPaper5.K1.SideAndRing (held)
open APFSib.JointSheets

def base : Held094.RingState :=
  (true, ![false,false,true,false,false,true,true,false])

def setup := Held094.setWord94 base base

def ready (s : Room) : Room := (s.1,Held094.memory94 base base)

/-- true retains the first ring's knock, false the second. -/
def spectator (tag : Bool) : Fin 2 := if tag then 1 else 0

def restore (k : Fin 2) := ((nativeWord k).append (nativeWord k)).append (nativeWord k)

def both (m : Memory) := afterMem 0 (afterMem 1 m)

def retag (tag : Bool) (m : Memory) :=
  let f := afterMem (spectator tag)
  f (f (f (both m)))

def turned (tag : Bool) (s : Room) : Room :=
  ((s.1.1, turnField s.1.2), retag tag s.2)

def kick (a tag : Bool) : Word Fr gTwo gTwo :=
  .cons (Split146.check a) (.cons (.knockBoth (0,0)) (restore (spectator tag)))

def route (first a tag : Bool) :=
  ((Intertwine146.history first []).append setup).append (kick a tag)

def tested (first a tag : Bool) := (route first a tag).append Sheet222.scan

def full (C : NNReal) (hr : Respects C) (s : Room) : Prop :=
  ∀ p, p = site ∨ p = remote → ∀ t ∈ (alignTwo C hr p).carried, t.val (Return.cls C s) = true

def toN (q : Num4) : APFTwoG.NumG := ⟨q.r,q.x,q.y,q.z⟩

def toJ (j : TwoWays.Joint2) : APFTwoG.TwoWays.Joint2 := (toN j.1, toN j.2)

def left (s : Room) := SourceMap146.scaled (SourceMap146.extractLeft s.1.2)

def right (s : Room) := SourceMap146.extractRight s.1.2

noncomputable def localEnd (a tag : Bool) := turned tag (SourceJoin146.start a)

noncomputable def l (a tag : Bool) := if a then localEnd true tag else SourceJoin146.start true

noncomputable def r (a tag : Bool) := if a then SourceJoin146.start false else localEnd false tag

/-- Apply the reference to the two upper headings BEFORE multiplying. -/
def heading (q : APFTwoG.NumG) : GaussianInt := ⟨q.r,q.x⟩

noncomputable def reading (a tag : Bool) : ℤ :=
  scoreJM (pairM (heading (toN (left (l a tag) site)))
    (heading (toN (right (r a tag) remote)))) Sheet222.ref

end Seeker.Homes223
