/-
APF Foundation Ledger — private research, Seeker 269
name: APFSeeker_the_original_epsilon_bill_counts_records_and_a_new_kept_key_would_add_one
title: The price at the two actual finishes is the same and any genuinely additional key increases it by at least one epsilon
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on instrument accounting, TwoWaysGrid, Raw267 and Balance268.
statement: The price at the two actual finishes is the same and any genuinely additional key increases it by at least one epsilon. Supplied original world and source. The timing is chosen.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_no_decoder_of_the_written_room_restores_the_two_actual_continuation_answers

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

open Seeker.Price086 (bill86)

theorem afterThree (w u : Word Fr gTwo gTwo) (h : charge w = keys)
    (k : Rec gTwo) (fresh : k ∉ keys) (used : k ∈ charge u) (ε : NNReal) :
    bill86 ε w = 3 * ε ∧ bill86 ε w + ε ≤ bill86 ε (w.append u) := by
  have four : calibration gTwo (insert k keys) = 4 := by
    change ((insert k keys).card : NNReal) = 4
    rw [Finset.card_insert_of_notMem fresh]
    have t : (keys.card : NNReal) = 3 := Fork240.basic
    push_cast
    rw [t]
    norm_num
  have incl : insert k keys ⊆ charge (w.append u) := by
    rw [charge_append,h]
    exact Finset.insert_subset (Finset.mem_union_right _ used) Finset.subset_union_left
  have low : calibration gTwo (insert k keys) ≤ calibration gTwo (charge (w.append u)) := by
    unfold calibration
    exact_mod_cast Finset.card_le_card incl
  rw [four] at low
  unfold bill86
  rw [h,Fork240.basic]
  refine ⟨mul_comm _ _,?_⟩
  exact le_trans (show ε * 3 + ε ≤ ε * 4 by apply le_of_eq; ring)
    (mul_le_mul_of_nonneg_left low (show 0 ≤ ε by positivity))

theorem noPriceRead (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) :
    ¬ ∃ read : Room → Room → Finset (Rec gTwo) → Prop, ∀ e : Bool,
      let x := start m true e
      read (written x) (ready x) (charge (Home263.route m true e)) ↔
        InClass C gTwo (src m) ⟨gTwo,offered m e⟩ := by
  rintro ⟨read,h⟩
  apply noRoomRead C hc hr m
  refine ⟨fun w f => read w f keys,?_⟩
  intro e
  have p := h e
  obtain ⟨_,_,_,_,_,_,_,_,_,_,r,_⟩ := Raw267.earlier C hc hr m e
  rw [r.2.2.1] at p
  exact p

end Seeker.Remainder269
