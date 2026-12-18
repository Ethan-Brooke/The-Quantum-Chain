/-
APF Foundation Ledger — private research, Seeker 268
name: APFSeeker_the_two_actual_arrivals_have_opposed_weights_one_to_one_and_nine_to_one
title: The early raw reference gives one to one and nine to one on the actual original approaches
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, record 200, Home263, Order264, Raw267 and Sib 592.
statement: The early raw reference gives one to one and nine to one on the actual original approaches. Supplied original world and source. The timing is chosen.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_each_turn_and_focus_preserves_the_comparison_of_opposed_weights
import Theorems.Thm_APFSeeker_the_original_first_write_reaches_its_designated_class_from_a_mixed_input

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

theorem sizes (r : D) (t : Bool) :
    let j := rows r t
    columnBalance j ∧
    up j = (if t then 2048 else 5760) ∧ down j = (if t then 2048 else 640) := by
  rcases r with ⟨a,b⟩
  dsimp only
  unfold columnBalance
  cases t <;> cases a <;> cases b <;> decide

theorem weightLaw (m : Memory) (t : Bool) :
    let x := here (start m t false)
    let y := here (incoming m t false)
    let z := here (written (start m t false))
    columnBalance x ∧ (rowBalance x ↔ balanced x) ∧
    up x = (if t then 2048 else 5760) ∧ down x = (if t then 2048 else 640) ∧
    up y = 16 * up x ∧ down y = 16 * down x ∧ up z = up y ∧ down z = down y ∧
    (balanced x ↔ t = true) ∧ (balanced y ↔ t = true) ∧ (balanced z ↔ t = true) := by
  intro x y z
  have a : x = rows (reference m) t := Raw267.beforeService m t false
  have b : y = joint (0,-4) x := by
    rw [a]
    exact Raw267.beforeWrite m t false
  have c : z = gainPair false y := by
    change (written (start m t false)).1.2 site site = _
    rw [Raw267.writerAction,onlyAtJ,if_pos ⟨rfl,rfl⟩]
    rfl
  obtain ⟨col,f,g⟩ := show columnBalance x ∧ up x = (if t then 2048 else 5760) ∧
      down x = (if t then 2048 else 640) by rw [a]; exact sizes _ _
  have s : balanced x ↔ t = true := by rw [balanced,f,g]; cases t <;> decide
  have u : balanced y ↔ t = true := by rw [b,gain _ _ (by decide)]; exact s
  refine ⟨col,margins x col,f,g,?_,?_,?_,?_,s,u,?_⟩
  · rw [b]; exact (scale (0,-4) x).1
  · rw [b]; exact (scale (0,-4) x).2
  · rw [c]; rfl
  · rw [c]; rfl
  · rw [c]; exact u

end Seeker.Balance268
