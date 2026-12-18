/-
APF Foundation Ledger — private research, Seeker 272
name: APFSeeker_the_fifth_contact_is_sharp_for_the_two_actual_service_outcomes
title: Five addresses are necessary and sufficient on the two histories with matched operation counts
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Before117, Source241, Remainder269 and Witness271.
statement: Five addresses are necessary and sufficient on the two histories with matched operation counts. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_no_continuation_reusing_the_four_contacts_distinguishes_the_completed_services

set_option autoImplicit false

namespace Seeker.Contact272

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond swapJ gainPair)
open APFPaper6.MarkGrid (tickField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Return (satisfies cls)
open Seeker.Before117 (mirror spin reflectAt reflectTick)
open Seeker.Source241 (written)
open Seeker.Fork240 (ready history)
open Seeker.Arrival255 (src)
open Seeker.Past245 (W)
open Seeker.Witness271 (four five slot atGate matched)

theorem needNew (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory)
    {g : Ctx} (v : Word Fr gTwo g)
    (diff : ¬ (InClass C gTwo (src m) ⟨g,(matched m true).append v⟩ ↔
      InClass C gTwo (src m) ⟨g,(matched m false).append v⟩)) :
    (∃ r ∈ charge v, ¬ allowed r) ∧
    ∀ e, 5 ≤ calibration gTwo (charge ((matched m e).append v)) := by
  have bad : ¬ inside (charge v) := fun h => diff (fromStart C hc hr m v h)
  unfold inside at bad
  push Not at bad
  refine ⟨bad,?_⟩
  intro e
  rw [charge_append,(Witness271.bothOrders C hc hr m e).2.2.1]
  have low : four.card = 4 := by
    have k : (four.card : NNReal) = 4 := Witness271.amounts.1
    exact_mod_cast k
  have large : four.card < (four ∪ charge v).card := by
    refine Finset.card_lt_card ⟨Finset.subset_union_left,?_⟩
    intro sub
    obtain ⟨r,h,b⟩ := bad
    exact b (included r (sub (Finset.mem_union_right _ h)))
  have n : 5 ≤ (four ∪ charge v).card := by omega
  change 5 ≤ ((four ∪ charge v).card : NNReal)
  exact_mod_cast n

theorem sharp (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) :
    (∀ {g : Ctx} (v : Word Fr gTwo g),
      InClass C gTwo (src m) ⟨g,(matched m true).append v⟩ ↔
      InClass C gTwo (src m) ⟨g,(matched m false).append v⟩) ↔
    cap C gTwo < 5 := by
  constructor
  · intro h
    by_contra! hi
    have a := h Witness271.next
    rw [Witness271.payNext C hc hr,Witness271.payNext C hc hr] at a
    exact (by decide : true ≠ false) (a.mpr ⟨rfl,hi⟩).1
  · intro lo g v
    by_contra d
    have high := (needNew C hc hr m v d).2
    apply d
    exact iff_of_false (fun h => (not_le.mpr lo) ((high true).trans h.2))
      (fun h => (not_le.mpr lo) ((high false).trans h.2))

theorem attained (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory)
    (hi : 5 ≤ cap C gTwo) :
    history C hr (src m) ((matched m false).append Witness271.next)
      (Witness271.doneRoom (ready (atGate m false))) five 5 ∧
    InClass C gTwo (src m) ⟨gTwo,(matched m false).append Witness271.next⟩ ∧
    ¬ ∃ z, Executes step ((matched m true).append Witness271.next) (src m) z := by
  refine ⟨Witness271.paidWitness C hc hr m,
    (Witness271.payNext C hc hr m false).mpr ⟨rfl,hi⟩,?_⟩
  rintro ⟨z,h⟩
  have a := (Start256.splitAfter (Witness271.bothOrders C hc hr m true).1 _ _).mp h
  obtain ⟨_,go,_⟩ := (executes_append step Source241.query Fork240.close _ _).mp a
  exact Witness271.dark C hc hr m ((Source241.queryRun _).mp ⟨_,go⟩)

end Seeker.Contact272
