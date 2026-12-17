/-
APF Foundation Ledger — private research, Seeker 212
name: APFSeeker_TheTwoCommutingDirectionsOfTheUninterruptedFront
title: Two commuting transverse steps on the leading plane of a native flight
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209–211. Original APFOne fragment semantics.
statement: Two commuting transverse steps on the leading plane of a native flight. Scope is the stated mathematics or the named original supplied-world readings and priced words.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_same_positive_probe_opens_after_either_intervention_and_fails_on_the_uninterrupted_trial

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

def march {A : Type} [AddCommMonoid A] (L R : A →+ A) (v : A) : ℕ → ℤ → A
  | 0, y => if y = 0 then v else 0
  | n+1, y => L (march L R v n (y-1)) + R (march L R v n (y+1))

abbrev Line := ℤ → ℂ

def pos : Line →+ Line where
  toFun f x := f (x-1) + I * f (x+1)
  map_zero' := by ext; simp
  map_add' f g := by funext x; simp; ring

def neg : Line →+ Line where
  toFun f x := I * f (x-1) + f (x+1)
  map_zero' := by ext; simp
  map_add' f g := by funext x; simp; ring

def point (u : ℂ) : Line := fun x => if x = 0 then u else 0
def center (k : ℕ) (u : ℂ) : Line := (pos ∘ neg)^[k] (point u)
def countLine (k : ℕ) := march (AddMonoidHom.id ℂ) (AddMonoidHom.id ℂ) 1 k
def sheet (v : C2) (n : ℕ) (y : ℤ) : Line :=
  march pos neg (point (v.1 + I*v.2)) n (y-1) +
  march pos neg (point (I*v.1 + v.2)) n (y+1)

def start (v : C2) (q : V3) : C2 := if q = site then v else 0
def wave (v : C2) (n : ℕ) := cRound^[n] (start v)
def tip (n : ℕ) : V3 := ⟨0,0,n⟩
def index (k : ℕ) := 2*k+2
def strength (k : ℕ) : ℂ := 2 * I^(k+1) * (Nat.choose (2*k+1) k : ℂ) * (k.choose (k/2) : ℂ)
def axis (k : ℕ) (v : C2) := if k % 2 = 0 then (v.2,v.1) else v
def nextFront (n : ℕ) := Coupling.trial.append (laps101 n)
end

end Seeker.Relay212
