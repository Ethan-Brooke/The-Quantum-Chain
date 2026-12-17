/-
APF Foundation Ledger — private research, Seeker 201
name: APFSeeker_FourSingleWayMakesDuringTheSameNineTicksAndTheClosingLap
title: Four prescribed single-way filters at the second or sixth tick of the same nine-tick flight
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 200 and 138, the original grid, opposed-pair writer and native clock.
statement: Four prescribed single-way filters at the second or sixth tick of the same nine-tick flight. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoIncomingRowsAndTheCostOfChangingOneOfThem

set_option autoImplicit false

namespace Seeker.Flanks201

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond)
open APFPaper6.MarkGrid (ahead behind)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (gainPair madePairF)
open Seeker.Clock200

open APFPaper6.TwoWaysGrid (madeF)

def atTwo : Ctx := ((0,2),APFMark.Inside.twoModulators)
def short : Word Fr gTwo atTwo := .cons (.grid _ (.tick2 (0,0))) (.single (.grid _ (.tick2 (0,1))))
def long : Word Fr atTwo gTwo := .cons (.grid _ (.tick2 (0,2))) Coupling.motion
def early (p : V3) : Word Fr gTwo gTwo :=
  short.append (.cons (.grid _ (.mk (0,2) false p false)) long)
def late (p : V3) (s : Bool) : Word Fr gTwo gTwo :=
  Coupling.motion.append (.cons (.grid _ (.mk (0,0) false p s)) Coupling.three)

def place : Bool → Bool → V3
  | false,false => ⟨1,1,-1⟩
  | false,true => ⟨1,2,0⟩
  | true,false => ⟨1,0,0⟩
  | true,true => hub

def route (a b : Bool) :=
  if a = b then late (place a b) (!a) else early (place a b)
def addr (a b : Bool) :=
  if a = b then TiedGrid.wayRec false (0,0) (place a b) (!a)
  else TiedGrid.wayRec false (0,2) (place a b) false

def prepared := seed (atom (-8) 0 0 0)
def dawn (p : V3) := right (right (tickSecond 0 (madeF false p false (move 2 prepared))))
def dusk (p : V3) (s : Bool) := right (madeF false p s (move 6 prepared))
def offered (a b : Bool) : JField :=
  if a = b then dusk (place a b) (!a) else dawn (place a b)
def weight (a : Bool) : ℤ := if a then 32 else 16
def low (a : Bool) : Joint2 := (⟨0,0,-weight a,0⟩,⟨0,0,0,0⟩)
def high (b : Bool) : Joint2 := (⟨0,0,0,weight b⟩,⟨0,0,0,0⟩)

def updated (x : Room) (r : TiedGrid.Rc) (F : JField) : Room :=
  ((Function.update x.1.1 r true,F),x.2)
noncomputable def waiting (a b : Bool) := updated s3 (addr a b) (offered a b)
noncomputable def joined (a b : Bool) : St afterOne :=
  (((waiting a b).1.1,tickSecond 1 (offered a b)),s3.2)
noncomputable def finished (a b : Bool) := carry (waiting a b) (right (offered a b))
def prefixWord (a b : Bool) := (path.append (route a b)).append pairReads
def totalWord (a b : Bool) := (prefixWord a b).append Coupling.three
noncomputable def sixKeys (a b : Bool) := insert (Sum.inl (addr a b)) fiveKeys

end Seeker.Flanks201
