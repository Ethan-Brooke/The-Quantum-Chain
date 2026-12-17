/-
APF Foundation Ledger — private research, Seeker 212
name: APFSeeker_ThePreviousStationAndTheRestOfTheUncapturedWave
title: The actual moving row split into the single station and its untouched complement for a mathematical accounting
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209–211. Original APFOne fragment semantics.
statement: The actual moving row split into the single station and its untouched complement for a mathematical accounting. Scope is the stated mathematics or the named original supplied-world readings and priced words.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_center_alone_does_not_close_and_distinct_incoming_fields_can_agree_on_the_whole_observed_line

set_option autoImplicit false
namespace Seeker.Relay212
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst tickSecond onlyAtJ gainPair swapJ madePairF)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open APFOne.TicksBeforePair (site)
open APFOne.CornerScalar (field joint num)
open APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Dispatch (Room keys)
open Seeker.Mirror209
open APFOne.LoadedInlet (fly)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Orbit101 (room101 laps101 lapRun101 lapCharge101)
open Seeker.Trial150 (launch Complete)
open Seeker.Return (satisfies)
open Seeker.Before117 (mirror reflectAt)
open Seeker.Lineage091 (move91 flightWord91)
open Complex
open Seeker.Relay211 (seed)
noncomputable section

def loadRow (u : Bool) := toC (selectRow u origin)
def fromRow (u : Bool) (k : ℕ) (q : V3) :=
  toC (selectRow u ((land k).1.2 site q))
def vertical (k : ℕ) (F : V3 → C2) : V3 → C2 :=
  fun p => F ⟨p.x,p.y,p.z-(index k:ℤ)⟩
def atStation (u : Bool) (k : ℕ) := vertical k (start (fromRow u k (station k)))
def elsewhere (u : Bool) (k : ℕ) := fromRow u k - atStation u k
def advanceSix (k : ℕ) (F : V3 → C2) := cRound (cRound F) (station (k+1))
def magnitudeHalf (k : ℕ) : ℕ := Nat.choose (2*k+1) k * k.choose (k/2)
end

end Seeker.Relay212
