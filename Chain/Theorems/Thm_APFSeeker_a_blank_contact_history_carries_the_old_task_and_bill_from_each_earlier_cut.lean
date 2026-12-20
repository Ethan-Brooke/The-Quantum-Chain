/-
APF Foundation Ledger — private research, Seeker 249
name: APFSeeker_a_blank_contact_history_carries_the_old_task_and_bill_from_each_earlier_cut
title: The first matching row fixes the earlier residue on every admitted prefix of the original service
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, APFOne.Agree, Timing247 and Origin248.
statement: The first matching row fixes the earlier residue on every admitted prefix of the original service. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_every_word_to_a_matched_blank_input_already_has_the_diagonal_reference
import Theorems.Thm_APFSeeker_the_service_after_both_presentations_keeps_the_entire_three_address_bill

set_option autoImplicit false

namespace Seeker.Contact249

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.RingTest (D readD rev J)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open Seeker.Fork240 (factors ready history)
open Seeker.Source241 (reaches)
open Seeker.Raw243 (native reset)
open Seeker.Past245
open Seeker.Loader244 (inlet)
open Seeker.Knock132 (nativeWord after)
open APFSib.JointSheets
open Seeker.Sheet222 (joint eqSign)
open Seeker.Test231 (twice testWord checked finish)
open Seeker.Homes223 (toJ toN)
open Seeker.Read246
open APFTwoG.TwoWays (firstOpen jcmul)
open LawsOfForm APFOccupant.AnyRings APFOccupant.RingWords
open APFMark.Inside (Wire twoModulators runWire drawCell readsCell firstOf secondOf signZ)

open Seeker.Timing247
open Seeker.Source242 (partner everyWord fragment)
open APFOne.FieldContinuation (Tree)

open Seeker.Origin248 (bottom entrance)
open Seeker.Raw243 (headings)
open Seeker.Knock132 (heldAfter nativeRuns nativeCost)
open Seeker.Source241 (actualTurn opposed alive)
open Seeker.Five097 (canonical97)

open Seeker.Origin248 (earlierSign counts)

/-- Apply the original blank-book union argument to the actual common gain. -/
theorem spend (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {x y : Room} {g : ℤ × ℤ} {m : Memory} {i : Bool} (w v : Word Fr gTwo gTwo)
    (e : Executes step w x (startAtGain g m i)) (t : history C hr (startAtGain g m i) v y keys 3) :
    InClass C gTwo x ⟨gTwo,w⟩ ∧ history C hr x (w.append v) y keys 3 := by
  have lim : charge w ⊆ keys := by
    intro r used
    cases r with
    | inl j => exact False.elim (Bool.false_ne_true ((First224.bookLaw w e j).mpr (.inr used)))
    | inr j =>
      rw [keys,ServingMotion.original_records]
      exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  have ex := (executes_append step w v x y).mpr ⟨_,e,t.1⟩
  have cost : charge (w.append v) = keys := by
    rw [charge_append,t.2.2.1,Finset.union_eq_right.mpr lim]
  refine ⟨⟨⟨_,e⟩,?_⟩,ex,t.2.1,cost,Relative225.price C _ _ _ ex _ cost _ Fork240.basic⟩
  change calibration gTwo (charge w) ≤ cap C gTwo
  have k := Fork240.capacity C hc
  rw [← Fork240.basic] at k
  exact le_trans (show calibration gTwo (charge w) ≤ calibration gTwo keys from
    Nat.cast_le.mpr (Finset.card_le_card lim)) k

theorem earlierTrial (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {x : Room} {g : ℤ × ℤ} {m : Memory} {i : Bool} (w : W)
    (e : Executes step w x (startAtGain g m i))
    (h : Agree (0,0) site bottom (startRow (startAtGain g m i))) :
    let s := startAtGain g m i
    full C hr s (packetAt g i) ∧
    diagonal x.1.2 ∧ (counts w).2 = 0 ∧
    (turnField^[(counts w).1]) x.1.2 = inlet (packetAt g i) ∧
    (Agree (0,0) site topCorner (endRow s) ↔ tag s = earlierSign x.1.2) ∧
    (∀ (n : ℕ) (d : D), fitsInput (pairRead (J^[n] d) d) i ↔
      n % 4 = if earlierSign x.1.2 then 0 else 2) ∧
    InClass C gTwo x ⟨gTwo,w⟩ ∧
    InClass C gTwo x ⟨gTwo,w.append service⟩ ∧
    history C hr x (w.append service) (ready (launch (packetAt g i))) keys 3 := by
  intro s
  have k := (calibrated g m i).1.mp h
  have nz : g ≠ (0,0) := fun bad => nonzero _ (k.symm.trans bad)
  have r := fullTrial C hc hr g nz m i
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hist⟩ := fullTrial C hc hr g nz m i
  obtain ⟨ad,u⟩ := spend C hc hr w service e hist
  obtain ⟨d,z,a,b⟩ := beforeContact w e h
  refine ⟨r,d,z,a,?_,?_,ad,u.2.2.2.2.1.mpr (Fork240.capacity C hc),u⟩
  · rw [b]
    have l : bothRows s ↔ Agree (0,0) site topCorner (endRow s) := and_iff_right h
    exact l.symm.trans (((matchRule g m i).1.trans (and_iff_right h)).trans (timing s i))
  · intro n p
    rw [b]
    exact waitIff n p i

end Seeker.Contact249
