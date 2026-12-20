/-
APF Foundation Ledger — private research, Seeker 268
name: APFSeeker_each_turn_and_focus_preserves_the_comparison_of_opposed_weights
title: Common nonzero gain and the opposed projection preserve balance while fixed orientation leaves the rows free
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, record 200, Home263, Order264, Raw267 and Sib 592.
statement: Common nonzero gain and the opposed projection preserve balance while fixed orientation leaves the rows free. Supplied original world and source. The timing is chosen.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoOpposedWeightsAtTheOriginalServiceEntry

set_option autoImplicit false

namespace Seeker.Balance268

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 jadd cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond gainPair swapJ)
open APFOne.CornerScalar (joint field num state)
open APFOne.WriterBoundary (addField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.Fork240 (history ready)
open Seeker.Source241 (written)
open Seeker.Arrival255 (src)
open Seeker.Home263 (start)
open Seeker.Order264 (cornerPath)
open Seeker.Return (satisfies cls)
open APFOne.LoadedInlet (fly)
open APFPaper6.TwoWaysGrid (gainPair)
open Seeker.Home263 (home)
open Seeker.Match128 (six)
open Seeker.Reference252 (localRing current unturned)
open Seeker.Contact249 (output headRead)
open Seeker.Origin248 (entrance)
open Seeker.RingTest (D J)

open Seeker.Raw267 (arrival here incoming reference rows)
open Seeker.FieldLap130 (afterLap lap)
open Seeker.Order264 (toCorner meet)

theorem scale (z : ℤ × ℤ) (j : Joint2) :
    up (joint z j) = weight z.1 z.2 * up j ∧
    down (joint z j) = weight z.1 z.2 * down j := by
  constructor <;> simp only [up,down,weight,joint,num,cmul] <;> ring

theorem gain (z : ℤ × ℤ) (j : Joint2) (hz : weight z.1 z.2 ≠ 0) :
    balanced (joint z j) ↔ balanced j := by
  rw [balanced,(scale z j).1,(scale z j).2,balanced]
  exact mul_right_inj' hz

theorem opposed (j : Joint2) :
    up (gainPair false j) = up j ∧ down (gainPair false j) = down j :=
  ⟨rfl,rfl⟩

theorem margins (j : Joint2) (col : columnBalance j) : rowBalance j ↔ balanced j := by
  unfold columnBalance at col
  unfold rowBalance balanced
  omega

theorem insufficient :
    ∃ j : Joint2, gainPair false j = j ∧ balanced j ∧ ¬ Raw267.definite j :=
  ⟨(⟨0,0,1,0⟩,⟨0,1,0,0⟩),by unfold balanced Raw267.definite; decide⟩

end Seeker.Balance268
