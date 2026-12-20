/-
APF Foundation Ledger — private research, Seeker 262
name: APFSeeker_any_selective_test_before_a_fresh_writer_keeps_an_extra_grid_entry_forever
title: Every successful selective test before a fresh writer leaves an extra grid entry and excludes the original carrier
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on paid continuation words, Paper 5 Supplement v7.33 on sign synchronization, TiedGrid, APFOne, Arrival255, Gate258 and Write259.
statement: Every successful selective test before a fresh writer leaves an extra grid entry and excludes the original carrier. Supplied original world and source. The earlier field test keeps its own address.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_only_new_address_is_the_chosen_row_of_the_lower_first_way

set_option autoImplicit false

namespace Seeker.Probe262

open APFPaper1.Continuation APFPaper6 APFOne
open APFPaper6.TurnRule3 (Num4 V3)
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField onlyAtJ zeroJ tickFirst tickSecond swapJ madeFirstF)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.Fork240 (ready history seed)
open Seeker.Source241 (written)
open Seeker.Loader244 (inlet)
open Seeker.Past245 (W)
open Seeker.Origin248 (bottom)
open Seeker.Arrival255 (src loadField rightSource)
open Seeker.Start256 (savedBit watch pause atTime remaining)
open Seeker.Write259 (cleared heading toReset)
open Seeker.FieldLap130 (lap afterLap)
open Seeker.Contact249 (packetAt)
open Seeker.Ancestry250 (gainFor)
open Seeker.Pair083 (named83)
open Seeker.Match128 (six)
open Seeker.Return (cls satisfies)

open Seeker.Gate258 (arrive offered lead blank)

theorem outside {k : TiedGrid.Rc} (h : k ≠ Write259.key) :
    (Sum.inl k : Rec gTwo) ∉ keys := by
  rw [keys,ServingMotion.original_records]
  intro e
  rcases Finset.mem_union.mp e with e | e
  · obtain ⟨j,hj,hk⟩ := Finset.mem_map.mp e
    have r : j = k := Sum.inl.inj hk
    exact h (r.symm.trans (Finset.mem_singleton.mp hj))
  · obtain ⟨_,_,q⟩ := Finset.mem_map.mp e
    cases q

theorem atLeastFour {s : Finset (Rec gTwo)} {k : TiedGrid.Rc}
    (off : k ≠ Write259.key) (u : Sum.inl k ∈ s) (a : keys ⊆ s) :
    4 ≤ calibration gTwo s := by
  have t : insert (Sum.inl k) keys ⊆ s := Finset.insert_subset u a
  have l := Finset.card_le_card t
  rw [Finset.card_insert_of_notMem (outside off)] at l
  have p := Fork240.basic
  change (keys.card : NNReal) = 3 at p
  change 4 ≤ (s.card : NNReal)
  have k' : keys.card = 3 := by exact_mod_cast p
  rw [k'] at l
  exact_mod_cast (show 4 ≤ s.card from l)

theorem priceOfTiming {g : Ctx} (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (i : Bool) (v : Word Fr gTwo g) {y : St g}
    (yes : offered C m i v) (no : ¬ offered C m (!i) v)
    (run : Executes step v (arrive m i) y) (fresh : y.1.1 Write259.key = false) :
    ∃ k : TiedGrid.Rc, k ≠ Write259.key ∧ y.1.1 k = true ∧
      (Sum.inl k : Rec gTwo) ∈ charge v ∧
      ∀ w : Word Fr g gTwo, ∀ z, Executes step w y z →
        z.1.1 k = true ∧ cls C z ≠ (alignTwo C hr site).carrier ∧
        4 ≤ calibration gTwo (charge ((((lead m i).append v).append w).append Coupling.trial)) := by
  have h : ∃ k, y.1.1 k = true := by
    by_contra absent
    have b : blank y := fun k => Bool.eq_false_iff.mpr (fun e => absent ⟨k,e⟩)
    exact no (Gate258.repeatOffer C m i (!i) v yes run b).1
  obtain ⟨k,lit⟩ := h
  have off : k ≠ Write259.key := by
    rintro rfl
    rw [fresh] at lit
    contradiction
  have pay : (Sum.inl k : Rec gTwo) ∈ charge v := by
    rcases (First224.bookLaw v run k).mp lit with a | a
    · rw [(Gate258.incoming m i).1 k] at a
      contradiction
    · exact a
  refine ⟨k,off,lit,pay,?_⟩
  intro w z p
  have keep := (First224.bookLaw w p k).mpr (Or.inl lit)
  refine ⟨keep,fun c => off ((Source241.exactBook C hc hr c k).mp keep),?_⟩
  rw [charge_append,charge_append,charge_append,Coupling.cost.2.1]
  apply atLeastFour off _ Finset.subset_union_right
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ pay))

end Seeker.Probe262
