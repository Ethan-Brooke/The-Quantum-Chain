/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 132
name: APFSeeker_the_original_settled_service_realizes_the_counted_quarter_turn_for_three_addresses
title: The original B06 serving word followed by one selected ring knock realizes K2 row 570 with its full task and three-address bill
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 132. Original named service 089, native one-place knock, K2 row 570 and complete spent-prefix admission.
statement: From either named starting bit, the original service reaches its designated writer and keeper. After settling, either native ring knock acts on the same receiver's counted number. The whole extended word serves the full family using the original address union.
-/
import Theorems.Thm_APFSeeker_the_original_one_place_knock_turns_only_its_held_ring_number
import Theorems.Thm_APFSeeker_the_original_one_place_knock_uses_the_served_receivers_three_keys
import Theorems.Thm_APFSeeker_trial_091_six_ticks_at_no_added_address_the_home_reading_that_opens_the_writer_the_named_return_and_the_suppliers_they_use
import Theorems.Thm_APFSeeker_the_other_ways_closing_read_keeps_the_task_and_costs_one_more_address

set_option autoImplicit false
open APFPaper1.Continuation APFOne APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open APFOne.OccupiedFlight (charge charge_append)
open APFPaper5.K1.SideAndRing (held)
open APFOccupant.RingWords APFOccupant.AnyRings
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (keys)
open Seeker.Return (cls satisfies)
open Seeker.Pair083 (named83)
open Seeker.Price086 (bill86)

namespace Seeker.Knock132

/-- Heldness is a consequence of the native knock on the held context at the reached cut. -/
theorem heldAfter (k : Fin 2) (m : Contact.Memory) (h : ∀ j, held (context89 m j)) :
    ∀ j, held (context89 (afterMem k m) j) := by
  rw [contextAction]
  intro j
  by_cases e : j = k
  · subst j
    simpa [knockAtCtx] using
      (TheFamilyOnTheRing.a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter _ (h k)).1
  · simpa [knockAtCtx, e, Ne.symm e] using h j

/-- The native mark wire preserves the entire grid component of its receiver. -/
theorem gridFixed (k : Fin 2) (s : Dispatch.Room) : (after k s).1 = s.1 := rfl

/-- The whole-budget and admission calculation applies to any reached cut of the original prefix. -/
theorem extended {x s : Dispatch.Room} (C : NNReal) (k : Fin 2)
    (served : Executes step serveThenSettle89 x s) (paid : charge serveThenSettle89 = keys)
    (ad : InClass C gTwo x ⟨gTwo,serveThenSettle89⟩) :
    Executes step (wholeWord k) x (after k s) ∧
    InClass C gTwo x ⟨gTwo,wholeWord k⟩ ∧ charge (wholeWord k) = keys ∧
    (∀ ε, bill86 ε (wholeWord k) = 3 * ε) ∧
    (∀ {t : Ctx} (u : Word Fr gTwo t), InClass C gTwo x ⟨t,(wholeWord k).append u⟩ ↔
      (∃ v, Executes step u (after k s) v) ∧ calibration gTwo (keys ∪ charge u) ≤ cap C gTwo) := by
  have complete : Executes step (wholeWord k) x (after k s) :=
    (executes_append step serveThenSettle89 (nativeWord k) x (after k s)).2 ⟨s,served,nativeRuns k s⟩
  have total : charge (wholeWord k) = keys := by
    change charge (serveThenSettle89.append (nativeWord k)) = keys
    rw [charge_append, paid, Finset.union_eq_left.mpr (nativeCost k)]
  have capacity := ad.2
  change calibration gTwo (charge serveThenSettle89) ≤ cap C gTwo at capacity
  rw [paid] at capacity
  refine ⟨complete,⟨⟨_,complete⟩,?_⟩,total,?_,?_⟩
  · change calibration gTwo (charge (wholeWord k)) ≤ cap C gTwo
    rw [total]
    exact capacity
  · intro ε
    change ε * calibration gTwo (charge (wholeWord k)) = 3 * ε
    rw [total, ServingMotion.exact_bill site, mul_comm]
  · intro t u
    rw [Close124.fitsAfter C _ complete, total]

/-- An original named service and its chosen native extension, with the actual write and keeper. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2) :
    let x := start site b named83
    let s := afterService89 named83
    let z := after k s
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧ InClass C gTwo x sameWord.val ∧
    Executes step Coupling.trial x (flatFinish named83) ∧
    step gTwo gTwo (writer site) (flatCut b named83) (flatWrite named83) ∧
    cls C (flatWrite named83) = (alignTwo C hr site).carrier ∧
    Executes step (pKeepTwo site).val.2 (flatWrite named83) (flatFinish named83) ∧
    satisfies C hr (flatFinish named83) ∧
    Executes step Load084.sweep84 (flatFinish named83) s ∧ charge Load084.sweep84 = ∅ ∧
    Executes step serveThenSettle89 x s ∧ satisfies C hr s ∧ (∀ j, held (context89 s.2 j)) ∧
    Executes step (nativeWord k) s z ∧ z.1 = s.1 ∧ (∀ j, held (context89 z.2 j)) ∧
    toCN (numN (tallyN (family89 z.2))) k = Complex.I * toCN (numN (tallyN (family89 s.2))) k ∧
    toCN (numN (tallyN (family89 z.2))) k ≠ toCN (numN (tallyN (family89 s.2))) k ∧
    (∀ j : Fin 2, j ≠ k → toCN (numN (tallyN (family89 z.2))) j =
      toCN (numN (tallyN (family89 s.2))) j) ∧
    Executes step (wholeWord k) x z ∧ InClass C gTwo x ⟨gTwo,wholeWord k⟩ ∧ satisfies C hr z ∧
    charge (nativeWord k) = {inrE gTwo k} ∧ charge (wholeWord k) = keys ∧
    (∀ ε : NNReal, bill86 ε (wholeWord k) = 3 * ε) ∧
    (∀ {t : Ctx} (u : Word Fr gTwo t), InClass C gTwo x ⟨t,(wholeWord k).append u⟩ ↔
      (∃ v, Executes step u z v) ∧ calibration gTwo (keys ∪ charge u) ≤ cap C gTwo) := by
  intro x s z
  obtain ⟨owner,member,word,originalAd,service,_,_,write,_,carrier,keeper,taskY,
    sweep,free,served,allowed,spent,_,taskS,_,both⟩ := Domain089.namedFirst89 C hc hr b
  obtain ⟨complete,ad,total,bill,future⟩ := @extended x s C k served spent allowed
  obtain ⟨turn,other⟩ := coordinates k s.2 (both k)
  exact ⟨owner, member, word, originalAd, service, write, carrier, keeper, taskY,
    sweep, free, served, taskS, both, nativeRuns k s, gridFixed k s,
    heldAfter k s.2 both, turn, chosen_changes k s.2 (both k), other,
    complete, ad, taskAt C hr k named83 taskS, nativeCharge k, total, bill, @future⟩

end Seeker.Knock132
