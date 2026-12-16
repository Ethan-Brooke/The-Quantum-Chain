/-
APF Foundation Ledger — private research, Seeker 212
name: APFSeeker_the_native_second_way_gives_the_opposite_row_at_each_successive_station
title: Binding the two components at the intermediate site to the moving cancellation in the complete field
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209–211. Original APFOne fragment semantics.
statement: Binding the two components at the intermediate site to the moving cancellation in the complete field. Scope is the stated mathematics or the named original supplied-world readings and priced words.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_every_even_depth_has_an_exact_nonzero_transport_with_alternating_exchange
import Definitions.Def_APFSeeker_TheMovingInterventionAndTwoFixedReadingsAtEachDepth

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

theorem alongRow (u : Bool) (n : ℕ) (q : V3) :
    toC (selectRow u ((room101 n served).1.2 site q)) =
      wave (toC (selectRow u origin)) n q := by
  cases u
  · exact congrArg Prod.snd (reached n q)
  exact congrArg Prod.fst (reached n q)

theorem toEast (k : ℕ) :
    parts k = cTick 1 (wave (source k) (2*k+1)) (eastAt k) := by
  have eq : (intermediate k).1.2 = tickSecond 1 (room101 (2*k+1) served).1.2 := by
    change tickSecond 1 (fly ((fly^[2*k]) served.1.2)) =
      tickSecond 1 ((fly^[2*k+1]) served.1.2)
    rw [Function.iterate_succ_apply']
  have a : see (intermediate k).1.2 site (eastAt k) =
      (cTick 1 (wave (toC origin.1) (2*k+1)) (eastAt k),
       cTick 1 (wave (toC origin.2) (2*k+1)) (eastAt k)) := by
    rw [eq,tickReads]
    simp only [move,cTick,reached]
  unfold parts source
  cases arm k
  · exact congrArg Prod.snd a
  exact congrArg Prod.fst a

theorem inputA (k : ℕ) :
    (parts k).1 = pos (sheet (source k) (2*k) (-1)) 1 := by
  rw [toEast]
  change (cRelay (wave (source k) (2*k+1) ⟨1,0-1,↑(2*k+1:ℕ)⟩)).1 = _
  rw [leading,zero_sub]
  rfl

theorem dark (k : ℕ) : entry k (land k) = 0 := by
  unfold entry land station
  rw [alongRow,leadingPair]
  by_cases h : k % 2 = 0 <;>
    simp [axis,arm,h,selectRow,toC,origin,smul_eq_mul]

theorem merge (k : ℕ) : entry k (land k) = (parts k).1 + I*(parts k).2 := by
  unfold entry land station
  rw [alongRow,toEast]
  change (wave (source k) ((2*k+1)+1) ⟨0,0,↑((2*k+1)+1:ℕ)⟩).2 = _
  rw [Nat.cast_succ,edgeRule]
  simp [eastAt,cTick,cRelay,behind,ahead,mul_sub,← mul_assoc]
end

end Seeker.Relay212
