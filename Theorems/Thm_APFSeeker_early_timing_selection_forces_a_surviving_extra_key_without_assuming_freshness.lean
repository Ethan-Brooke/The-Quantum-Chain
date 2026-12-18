/-
APF Foundation Ledger — private research, Seeker 264
name: APFSeeker_early_timing_selection_forces_a_surviving_extra_key_without_assuming_freshness
title: Any distinguishing admission before the second return retains a fourth key and excludes the old writer class
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, APFOne, Gate258, Write259 and Probe262.
statement: Any distinguishing admission before the second return retains a fourth key and excludes the old writer class. Supplied original world and source. The two clock positions are offered.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_home_pair_key_cannot_be_used_to_discriminate_before_the_second_return
import Theorems.Thm_APFSeeker_the_same_record_can_survive_either_knock_order_but_the_fixed_cut_matters

set_option autoImplicit false

namespace Seeker.Order264

open APFPaper1.Continuation APFPaper6 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Derivation (sameWord)
open Seeker.Past245 (W)
open Seeker.Knock132 (nativeWord after)
open Seeker.Contact249 (choose upper)
open Seeker.Past245 (twiceHere)
open Seeker.Timing247 (onset captured)
open Seeker.Arrival255 (src delay later)
open Seeker.Start256 (pause atTime savedBit watch remaining splitAfter)
open Seeker.Gate258 (lead arrive agrees)
open Seeker.Write259 (cleared focused)
open Seeker.Probe262 (gate ask spent)
open Seeker.Fork240 (history ready)
open Seeker.Source241 (written)
open Seeker.FieldLap130 (lap)
open Seeker.Match128 (six)

theorem price {g : Ctx} (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (i : Bool) (v : Word Fr gTwo g)
    (earlyCut : window v) (yes : Gate258.offered C m i v)
    (no : ¬ Gate258.offered C m (!i) v) :
    ∃ k : TiedGrid.Rc, k ≠ Write259.key ∧ (Sum.inl k : Rec gTwo) ∈ charge v ∧
      ∀ y, Executes step v (arrive m i) y →
        y.1.1 k = true ∧ ∀ w : Word Fr g gTwo, ∀ z, Executes step w y z →
          z.1.1 k = true ∧ Return.cls C z ≠ (alignTwo C hr site).carrier ∧
          4 ≤ calibration gTwo (charge ((((lead m i).append v).append w).append Coupling.trial)) := by
  have h : ∃ k : TiedGrid.Rc, k ≠ Write259.key ∧ (Sum.inl k : Rec gTwo) ∈ charge v := by
    by_contra bad
    have only : homeOnly (charge v) := fun j used =>
      Classical.byContradiction (fun off => bad ⟨j,off,used⟩)
    exact no (oldKeys C m i (!i) v earlyCut only yes).1
  obtain ⟨k,off,pay⟩ := h
  refine ⟨k,off,pay,?_⟩
  intro y run
  have lit := (First224.bookLaw v run k).mpr (Or.inr pay)
  refine ⟨lit,?_⟩
  intro w z p
  have keep := (First224.bookLaw w p k).mpr (Or.inl lit)
  refine ⟨keep,fun c => off ((Source241.exactBook C hc hr c k).mp keep),?_⟩
  rw [charge_append,charge_append,charge_append,Coupling.cost.2.1]
  apply Probe262.atLeastFour off _ Finset.subset_union_right
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ pay))

theorem attained (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (h4 : 4 ≤ cap C gTwo) (m : Memory) (i : Bool) :
    let y := ready (Probe262.start m i)
    window (sample i) ∧ Gate258.offered C m i (sample i) ∧
    ¬ Gate258.offered C m (!i) (sample i) ∧
    InClass C gTwo (src m) ⟨gTwo,checked i (savedBit m) i⟩ ∧
    history C hr (src m) (checked i (savedBit m) i) y (spent i) 4 := by
  intro y
  have payment := Probe262.amount i
  have fit : charge onset ∪ charge (sample i) ⊆ spent i := by
    rw [sampleCost]
    exact Finset.union_subset
      (Finset.Subset.trans (Timing247.enter (src m)).2.1 (Finset.subset_insert _ _))
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
  have le : calibration gTwo (charge onset ∪ charge (sample i)) ≤
      calibration gTwo (spent i) := by
    unfold calibration
    exact_mod_cast Finset.card_le_card fit
  refine ⟨⟨trivial,trivial⟩,(Gate258.admission C m i _).mpr
    ⟨⟨_,(sampleAt m i i _).mpr ⟨rfl,rfl⟩⟩,le.trans (payment.le.trans h4)⟩,?_,
    (admitted C hc hr m _ _ _).mpr ⟨rfl,rfl,h4⟩,(early C hc hr m i).2.2.2.2.2⟩
  intro a
  obtain ⟨z,r⟩ := ((Gate258.admission C m (!i) (sample i)).mp a).1
  have e := ((sampleAt m (!i) i z).mp r).1
  cases i <;> contradiction

end Seeker.Order264
