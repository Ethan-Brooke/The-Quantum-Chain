/-
APF Foundation Ledger — private research, Seeker 269
name: APFSeeker_the_two_parts_account_for_every_field_entry_and_their_squared_weights
title: Every field entry and its squared weight divide exactly between the kept and omitted parts
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on instrument accounting, TwoWaysGrid, Raw267 and Balance268.
statement: Every field entry and its squared weight divide exactly between the kept and omitted parts. Supplied original world and source. The timing is chosen.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheComplementAtTheOriginalPairWrite

set_option autoImplicit false

namespace Seeker.Remainder269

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

theorem splitField (F : JField) : addField (kept F) (rest F) = F := by
  funext p q
  by_cases h : p = site ∧ q = site
  · obtain ⟨rfl,rfl⟩ := h
    simp [addField,kept,TwoWaysGrid.madePairF,onlyAtJ,rest,gainPair,jadd,nadd]
  · simp [addField,kept,TwoWaysGrid.madePairF,onlyAtJ,rest,h,jadd,nadd,zeroJ]

theorem splitWeight (F : JField) (p q : V3) :
    squared (kept F p q) + squared (rest F p q) = squared (F p q) := by
  by_cases h : p = site ∧ q = site
  · obtain ⟨rfl,rfl⟩ := h
    simp [squared,square,kept,TwoWaysGrid.madePairF,onlyAtJ,rest,gainPair]
    ring
  · simp [squared,square,kept,TwoWaysGrid.madePairF,onlyAtJ,rest,h,zeroJ]

theorem disjointParts (F : JField) :
    kept (kept F) = kept F ∧ kept (rest F) = (fun _ _ => zeroJ) ∧
    rest (kept F) = (fun _ _ => zeroJ) := by
  refine ⟨?_,?_,?_⟩ <;> funext p q <;>
    by_cases h : p = site ∧ q = site <;>
    simp [kept,TwoWaysGrid.madePairF,onlyAtJ,rest,gainPair,h,zeroJ]

theorem relayWeight (z : Num4) : square (MarkWorld.relay z) = 2 * square z := by
  simp only [square,MarkWorld.relay]
  ring

end Seeker.Remainder269
