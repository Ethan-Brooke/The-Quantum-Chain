/-
APF Foundation Ledger — private research, Seeker 212
name: APFSeeker_TheMovingInterventionAndTwoFixedReadingsAtEachDepth
title: Native fourth-tick filter translated along the front with the literal lower and reference detector addresses
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209–211. Original APFOne fragment semantics.
statement: Native fourth-tick filter translated along the front with the literal lower and reference detector addresses. Scope is the stated mathematics or the named original supplied-world readings and priced words.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_leading_plane_is_the_actual_second_way_of_the_uncaptured_service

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

def weightA (k : ℕ) := (Nat.choose (2*k) (k+1) : ℂ)
def weightB (k : ℕ) := (Nat.choose (2*k) k : ℂ)
def delta (k : ℕ) : ℂ := (weightB k - weightA k) * I^k * (k.choose (k/2) : ℂ)
def signal (k : ℕ) : ℂ := delta k * (-4*I)
def arm (k : ℕ) := decide (k % 2 = 0)
def selectRow (u : Bool) (w : Joint2) : Num4 := if u then w.1 else w.2
def source (k : ℕ) := toC (selectRow (arm k) origin)
def station (k : ℕ) := tip (index k)
def eastAt (k : ℕ) : V3 := ⟨1,0,(2*k+1:ℕ)⟩
def here (k : ℕ) := room101 (2*k) served
def intermediate (k : ℕ) := Relay211.middle (here k)
def land (k : ℕ) := room101 (index k) served
def filterAt (k : ℕ) (s : Bool) : Fr ((0,1),gTwo.2) ((0,1),gTwo.2) :=
  .grid _ (.mk (0,1) false (eastAt k) s)
def clipped (k : ℕ) (s : Bool) := act (filterAt k s) (intermediate k)
def arrived (k : ℕ) (s : Bool) : Room :=
  (((clipped k s).1.1,Relay211.onward (clipped k s).1.2),(clipped k s).2)
def filtered (k : ℕ) (s : Bool) :=
  ((Relay211.firstFour.append (Word.single (filterAt k s))).append Relay211.nextTwo)
def runFiltered (k : ℕ) (s : Bool) := (nextFront (2*k)).append (filtered k s)
def probe (k : ℕ) : Fr gTwo gTwo := .grid _ (.mk (0,0) false (station k) false)
def rowProbe (k : ℕ) : Fr gTwo gTwo := .grid _ (.mk (0,0) true site (arm k))
def test (k : ℕ) :=
  ((Word.single (probe k)).append (Word.single (Fr.grid gTwo.2 (.rd (0,0) false (station k) false)))).append
  ((Word.single (rowProbe k)).append (Word.single (Fr.grid gTwo.2 (.rd (0,0) true site (arm k)))))
def detected (k : ℕ) (x : Room) := act (rowProbe k) (act (probe k) x)
def filterKey (k : ℕ) (s : Bool) : Rec gTwo := .inl (TiedGrid.wayRec false (0,1) (eastAt k) s)
def probeKey (k : ℕ) : Rec gTwo := .inl (TiedGrid.wayRec false (0,0) (station k) false)
def rowKey (k : ℕ) : Rec gTwo := .inl (TiedGrid.wayRec true (0,0) site (arm k))
def entry (k : ℕ) (x : Room) := (toC (selectRow (arm k) (x.1.2 site (station k)))).2
def parts (k : ℕ) := toC (selectRow (arm k) ((intermediate k).1.2 site (eastAt k)))
end

end Seeker.Relay212
