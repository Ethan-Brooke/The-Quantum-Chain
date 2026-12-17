/-
APF Foundation Ledger — private research, Seeker 243
name: APFSeeker_TheTwoModulatorNumberAcrossTwoOriginalKnocks
title: Read the existing two-modulator number before and after one or two selected knocks
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Knock132 and Seeker 242.
statement: Read the existing two-modulator number before and after one or two selected knocks. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_earlier_amplitudes_decide_any_localized_launch_without_a_chosen_product

set_option autoImplicit false

namespace Seeker.Raw243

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
open Seeker.Fork240 Seeker.Source241 Seeker.Source242

open APFMark.Inside (numOfTwo firstOf secondOf)

/-- The existing number, read from the two modulators in one memory. -/
def native (m : Memory) := numOfTwo (firstOf m) (secondOf m)

def headings (x y : D) : Num4 := ⟨signZ x.1,signZ x.2,signZ y.1,signZ y.2⟩

def twice (k : Fin 2) := (sample k).append (Knock132.nativeWord k)
def twiceAt (k : Fin 2) (s : Room) := Knock132.after k (sampled k s)
noncomputable def rejoin (k : Fin 2) := ((twice k).append reset).append (FieldLap130.lap false)

end Seeker.Raw243
