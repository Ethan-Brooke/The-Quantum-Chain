/-
APF Foundation Ledger — private research, Seeker 240
name: APFSeeker_TheTwoUnfilteredHopsOfTheOriginalServedField
title: One hop of each way with no intervening making and a later pair of tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, original grid, Homes223 and Relative225.
statement: One hop of each way with no intervening making and a later pair of tests. The native ticks and the detector offers are the specified continuations.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_common_seven_key_preparation_and_each_flight_keep_the_original_trial
import Theorems.Thm_APFSeeker_the_registered_turn_matches_either_home_and_the_extra_sign_is_chosen

set_option autoImplicit false

namespace Seeker.Fork240

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond)
open APFMark.Inside (twoModulators)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.Price086 (bill86)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut)

abbrev mid : Ctx := ((0,1),twoModulators)
abbrev both : Ctx := ((1,1),twoModulators)
def pos (a : Bool) : V3 := ⟨0, if a then 1 else -1, 0⟩

def raw (a b c d : ℤ) : TwoWays.Joint2 := (⟨0,0,a,b⟩,⟨c,d,0,0⟩)
def seed (a b c d : ℤ) := onlyAtJ site site (raw a b c d)
def split (F : JField) := tickSecond 1 F
def mix (F : JField) := tickFirst 1 (split F)
def live := seed 0 (-4) 0 4

def out : Fr gTwo mid := .grid _ (.tick2 (0,0))
def across : Fr mid both := .grid _ (.tick1 (0,1))
def hops : Word Fr gTwo both := .cons out (.single across)
def past (s : Room) : St mid := act out s
def joined (s : Room) : St both := act across (past s)

/-- Finish both clock rounds without reading the two outputs. -/
def close : Word Fr both gTwo :=
  .cons (.grid _ (.tick1 (1,1))) (.cons (.grid _ (.tick1 (2,1)))
    (.cons (.grid _ (.tick2 (0,1))) (.single (.grid _ (.tick2 (0,2))))))
def endRoom (s : St both) : Room :=
  ((s.1.1,tickSecond 0 (tickSecond 2 (tickFirst 0 (tickFirst 2 s.1.2)))),s.2)

def entry (w a : Bool) := TiedGrid.wayRec w (1,1) (pos a) a
def key (w a : Bool) : Rec gTwo := .inl (entry w a)
def takeSide (w a : Bool) : Fr both both := .grid _ (.mk (1,1) w (pos a) a)
def check (w a : Bool) : Fr both both := .grid _ (.rd (1,1) w (pos a) a)
def after (s : St both) (w a : Bool) := act (takeSide w a) s
def first (s : St both) (a : Bool) := after s true a
def last (s : St both) (a b : Bool) := after (first s a) false b
def singleTest (a : Bool) : Word Fr both both :=
  .cons (takeSide true a) (.single (check true a))
def readBoth (a b : Bool) : Word Fr both both :=
  .cons (takeSide false b) (.cons (check false b) (.single (check true a)))
def test (a b : Bool) := (singleTest a).append (readBoth a b)

def launch := Coupling.trial.append hops
def passive := launch.append close
def once (a : Bool) := (launch.append (singleTest a)).append close
def twice (a b : Bool) := (launch.append (test a b)).append close
noncomputable def start (k : Bool) := FirstPairRecord.start site k named83
noncomputable def here := joined (flatFinish named83)
noncomputable def four (a : Bool) := insert (key true a) keys
noncomputable def five (a b : Bool) := insert (key false b) (four a)

end Seeker.Fork240
