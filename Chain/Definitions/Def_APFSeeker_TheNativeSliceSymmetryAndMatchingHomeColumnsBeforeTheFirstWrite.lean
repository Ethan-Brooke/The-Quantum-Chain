/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_TheNativeSliceSymmetryAndMatchingHomeColumnsBeforeTheFirstWrite
title: The native symmetry and the home column visible to a three-key word
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 37 Supplement v0.17, original APFOne and Paper 6 grid, 111A item 3, Seeker 115 and 116.
status: Supplied original world. The arbitrary length criterion is about the original gain.
statement: Count second-way ticks separately and compare all aligned home columns up to two nonzero scalar multipliers.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_earlier_gate_fixes_the_next_service_clock_but_one_more_flight_gives_the_same_answer_as_the_return

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.MarkGrid (tickField onlyAt behind ahead)
open APFPaper6.MarkWorld (relay)
open APFPaper6.TwoWays (Joint2 cmul)
open APFPaper6.TwoWaysGrid (JField tickFirst tickSecond swapJ zeroJ gainPair onlyAtJ)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.CornerScalar (state joint field num)
open APFOne.LoadedInlet (fly)
open APFOne.TicksBeforePair (site)
open Seeker.FlightSymbol (Slice gain advance impulse exchange)
open Seeker.Dispatch (keys Room)
open Seeker.Derivation (sameWord flatFinish)
open Seeker.Orbit101 (room101 laps101 lapRun101 lapCharge101 roomAdd101)
open Seeker.Return (satisfies)
open Seeker.Order102 (previous102)
open Seeker.Price086 (bill86)
open Seeker.Reuse116

namespace Seeker.Before117

/-- The historical plane reflection at the three successive axes. -/
def mirror (p : V3) : V3 := ⟨p.x,-p.y,-p.z⟩

def spin : Fin 3 → Num4 → Num4
  | ⟨0,_⟩, d => ⟨d.r,d.x,-d.y,-d.z⟩
  | ⟨1,_⟩, d => ⟨d.y,d.z,d.r,d.x⟩
  | ⟨2,_⟩, d => ⟨-d.z,d.y,d.x,-d.r⟩

def reflectAt (a : Fin 3) (f : Slice) : Slice := fun q => spin a (f (mirror q))

/-- Finish an incomplete flight of the second way on its actual clock. -/
def align (a : Fin 3) (F : JField) : JField :=
  if a = 0 then F else if a = 1 then tickSecond 0 (tickSecond 2 F) else tickSecond 0 F

def due (a : Fin 3) : ℕ := if a = 0 then 0 else if a = 1 then 2 else 1

def viewAt (a : Fin 3) (k : ℕ) (F : JField) := (fly^[k]) (align a F)

/-- The same multipliers compare every first-way position at the second home. -/
def Matches (a : Fin 3) (t : ℕ) (F G : JField) : Prop :=
  ∀ k : ℕ, due a + 3*k ≤ t → ∃ v w : ℤ × ℤ, v ≠ (0,0) ∧ w ≠ (0,0) ∧
    ∀ p, joint v (viewAt a k F p site) = joint w (viewAt a k G p site)

def secondGrid : {a b : GCtx} → TiedGrid.Fr a b → ℕ
  | _,_, .tick2 _ => 1
  | _,_, .tick1 _ => 0
  | _,_, .mk .. => 0
  | _,_, .mkPair .. => 0
  | _,_, .rd .. => 0
  | _,_, .rdPair .. => 0

def secondFrag : {g h : Ctx} → Fr g h → ℕ
  | _,_, .grid _ f => secondGrid f
  | _,_, .marks .. => 0
  | _,_, .knockBoth _ => 0

def seconds {g h : Ctx} : Word Fr g h → ℕ
  | .nil _ => 0
  | .cons f w => secondFrag f + seconds w

/-- The two named reaches of 116 agree on every old-key future. -/
def SameTests (C : NNReal) (x : Room) (b : Bool) : Prop :=
  ∀ (u : WordFrom Fr gTwo), resource gTwo u ⊆ keys →
    (remaining C x (prefixWord b .recover) u ↔ remaining C x (prefixWord b .onward) u)

end Seeker.Before117
