/-
APF Foundation Ledger — private research, Seeker 212
name: APFSeeker_TheMovingLineOfPairedReadingsAndTheTwoPlaceComparison
title: The entire even transverse line at the wavefront and two distinct launch positions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209–211. Original APFOne fragment semantics.
statement: The entire even transverse line at the wavefront and two distinct launch positions. Scope is the stated mathematics or the named original supplied-world readings and priced words.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_each_station_has_a_dark_arrival_and_two_six_key_positive_trials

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

def crossSection (k : ℕ) (t : ℤ) : V3 := ⟨2*t,0,index k⟩
def weight (k : ℕ) : ℂ := 2 * I^(k+1) * (Nat.choose (2*k+1) k : ℂ)
def response (v : C2) (k : ℕ) (t : ℤ) : ℂ :=
  weight k * (countLine k t * v.1 + countLine k (t+1) * v.2)
def observe (F : V3 → C2) (k : ℕ) (t : ℤ) := (cRound^[index k] F) (crossSection k t)
def translate (d : ℤ) (F : V3 → C2) : V3 → C2 := fun q => F ⟨q.x-2*d,q.y,q.z⟩
def pair (v w : C2) := start v + translate (-1) (start w)
def measured (u : Bool) (k : ℕ) (t : ℤ) :=
  toC (selectRow u ((land k).1.2 site (crossSection k t)))
def closedLine (F : V3 → C2) : Prop :=
  ∀ (k : ℕ) (t : ℤ), ((k:ℂ)+2) • observe F (k+1) t =
    (2 * I * (2*(k:ℂ)+3)) • (observe F k (t-1) + observe F k (t+1))
end

end Seeker.Relay212
