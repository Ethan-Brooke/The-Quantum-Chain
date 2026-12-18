/-
APF Foundation Ledger — private research, Seeker 265
name: APFSeeker_the_actual_step_carries_the_sum_and_every_positive_guard_has_a_supplier
title: The native action transports addition and a successful guard has a successful input
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, APFOne, Fork240, Source242, Home263 and Order264.
statement: The native action transports addition and a successful guard has a successful input. Supplied original world and source. The source and the two approach lengths are given.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_way_and_pair_acquisition_are_additive_and_cannot_start_on_two_dark_inputs

set_option autoImplicit false

namespace Seeker.Next265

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

theorem tickAdd (k : Fin 3) (F G : JField) :
    tickFirst k (addField F G) = addField (tickFirst k F) (tickFirst k G) := by
  funext p q
  apply Prod.ext <;> apply Num4.ext <;>
    simp [tickFirst,swapJ,addField,jadd,nadd,MarkGrid.tickField,MarkWorld.relay] <;> ring

theorem turnAdd (F G : JField) :
    turnField (addField F G) = addField (turnField F) (turnField G) := by
  funext p q
  apply Prod.ext <;> apply Num4.ext <;>
    simp [turnField,turnJ,turnInPlace,uTurn,qmul,addField,jadd,nadd] <;> ring

theorem fragment {g h : Ctx} (f : Fr g h) (x y : St g) :
    (runs f (plus x y) → runs f x ∨ runs f y) ∧
    act f (plus x y) = plus (act f x) (act f y) := by
  cases f with
  | marks _ _ => exact ⟨Or.inl,rfl⟩
  | knockBoth => exact ⟨Or.inl,Prod.ext (Prod.ext rfl (turnAdd _ _)) rfl⟩
  | grid _ k =>
    cases k with
    | rd | rdPair => exact ⟨Or.inl,rfl⟩
    | tick1 => exact ⟨Or.inl,Prod.ext (Prod.ext rfl (tickAdd _ _ _)) rfl⟩
    | tick2 => exact ⟨Or.inl,Prod.ext (Prod.ext rfl (Home100.additiveTick _ _ _)) rfl⟩
    | mk w p s => exact ⟨way _ _ w p s,Prod.ext (Prod.ext rfl (wayAdd _ _ _ _ _)) rfl⟩
    | mkPair p s =>
      exact ⟨both _ _ s,Prod.ext (Prod.ext rfl (pairAdd _ _ p s)) rfl⟩

end Seeker.Next265
