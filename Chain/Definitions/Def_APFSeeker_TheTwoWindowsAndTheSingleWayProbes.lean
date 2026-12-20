/-
APF Foundation Ledger — private research, Seeker 244
name: APFSeeker_TheTwoWindowsAndTheSingleWayProbes
title: Two pre-write number pairs on a common preparation and the two separate one-address tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Source242 and Raw243.
statement: Two pre-write number pairs on a common preparation and the two separate one-address tests. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoLiveEdgesOfAFullIncomingPair

set_option autoImplicit false

namespace Seeker.Loader244

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ gainPair tickFirst tickSecond)
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut zeroGain)
open Seeker.RingTest (D J rev readD)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open APFPaper5.K1.SideAndRing (held)
open APFMark.Inside (signZ twoModulators)
open Seeker.Fork240 Seeker.Source241 Seeker.Source242 Seeker.Raw243
open APFPaper6.MarkWorld (SideOpen relay)
open APFPaper6.MarkGrid (ahead behind tickField)
open APFPaper6.TwoWaysGrid (swapJ openSecondAt madeF madePairF)
open APFOne.CornerScalar (field joint num)
open Seeker.Coupling (height)

open APFMark.Inside (twoModulators)
open Seeker.Knock132 (afterMem)

/-- Full joint predicted by two knocks at place zero on the held memory. -/
def demand (m : Memory) := pairOf (native m) (native (afterMem 0 (afterMem 0 m)))

/-- A preliminary knock, then the same pair of knocks. -/
def shifted := (twice 0).append (Knock132.nativeWord 0)
def shiftedAt (s : Room) := Knock132.after 0 (twiceAt 0 s)
noncomputable def shiftLead := (shifted.append reset).append (FieldLap130.lap false)

/-- The original marks determine the numerical comparison. -/
noncomputable def baseMemory : Memory :=
  (Return.settled (LoadedInlet.blank named83 (fun _ _ => zeroJ))).2
noncomputable def prepared : Room := prior (initial (demand baseMemory))
noncomputable def launchRoom : Room := CornerScalar.state (8,0) (initial (demand baseMemory))

def point (b : Bool) := if b then ahead 1 site else behind 1 site
def branch (b : Bool) (F : JField) : Prop :=
  TwoWaysGrid.openAt true (point b) b (tickFirst 1 F)
def splitLight (F : JField) := branch true F ∧ branch false F
def nextCtx : Ctx := ((1,0),twoModulators)
def test (b : Bool) : Word Fr gTwo nextCtx :=
  .cons (.grid _ (.tick1 (0,0))) (.single (.grid _ (.mk (1,0) true (point b) b)))

end Seeker.Loader244
