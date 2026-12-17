/-
APF Foundation Ledger — private research, Seeker 246
name: APFSeeker_the_same_actual_four_offers_on_both_old_inputs_agree_with_the_fold_but_only_one_incoming_row_test
title: A single offered raw sequence per starting memory witnesses identical answers and only one correct input row test
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33 Q4C, K4 row 2272, Seeker 231 and 245, records 196, 198 and 214.
statement: A single offered raw sequence per starting memory witnesses identical answers and only one correct input row test. Original world supplied. Comparisons on the declared cuts only.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_same_row_addition_picks_out_exactly_one_of_the_two_calibrated_earlier_inputs
import Theorems.Thm_APFSeeker_the_entire_four_check_sequence_can_precede_the_original_writer_on_the_same_three_addresses
import Theorems.Thm_APFSeeker_no_native_offer_or_common_mark_decoder_supplies_the_missing_row_sum_bit

set_option autoImplicit false

namespace Seeker.Read246

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.RingTest (D readD)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open APFMark.Inside (signZ)
open Seeker.Fork240 (factors ready history)
open Seeker.Source241 (reaches)
open Seeker.Raw243 (native reset)
open Seeker.Past245
open Seeker.Loader244 (inlet)
open Seeker.Knock132 (nativeWord)
open APFSib.JointSheets
open Seeker.Sheet222 (joint)
open Seeker.Test231 (twice testWord checked finish nextCut lastCut)
open Seeker.Homes223 (toJ toN)

open APFTwoG.TwoWays (firstOpen)

theorem fixedTrial (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) :
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧
    ∃ A : JointM, ∀ i : Bool,
      let p := factors i i
      let s := source m p
      ∃ u z : Room,
        let j := unpack A (joint (finish A (twice A) z).2)
        let q := pairOf (native u.2) (native z.2)
        Executes step buildUp s u ∧ stable u ∧
        (∀ k, context89 u.2 k = context89 (Return.settled s).2 0) ∧
        Executes step twiceHere u z ∧ stable z ∧ z.1 = s.1 ∧
        (∀ D', Return.cls D' z = Return.cls D' ((z.1.1,inlet q),z.2)) ∧
        A = joint z.2 ∧ exposed z ∧
        j = toJ q ∧ firstOpen true (merge j) ∧
        ((firstOpen true (merge j) ↔ answer p) ↔ i = true) ∧
        Executes step (common.append (offerAll A)) s (endCheck z) ∧
        Executes step (reset.append (FieldLap130.lap false)) (endCheck z) (launch p) ∧
        reaches C hr (launch p) ∧ InClass C gTwo s ⟨gTwo,prepared A⟩ ∧
        history C hr s (prepared A) (ready (launch p)) keys 3 := by
  obtain ⟨owner,proto,word,_,u₀,z₀,a₀,_,_,_,b₀,_⟩ := fixedHistory C hc hr true m
  have e₀ : Executes step common (source m (factors true true)) z₀ :=
    (executes_append step _ _ _ _).mpr ⟨u₀,a₀,b₀⟩
  refine ⟨owner,proto,word,joint z₀.2,?_⟩
  intro i p s
  obtain ⟨_,_,_,_,u,z,a,h,_,d,e,k,g,eq,profile,_⟩ := fixedHistory C hc hr i m
  have run : Executes step common s z := (executes_append step _ _ _ _).mpr ⟨u,a,e⟩
  have mark := (First224.separate _ e₀ run).1 rfl
  have same : joint z₀.2 = joint z.2 := congrArg joint mark
  have grid : z.1.2 = inlet p := congrArg Prod.snd g
  have book : ∀ b, z.1.1 b = false := by rw [g]; exact fun _ => rfl
  obtain ⟨seen,pre,_,matchQ,rest⟩ := withChecks C hc hr s u z buildUp p
    ⟨(oldControl i).1,(oldControl i).2.1⟩ a h e k (sharing s).1 book grid
  have yes : firstOpen true (merge (toJ (pairOf (native u.2) (native z.2)))) := by
    rw [eq]
    rcases diagonal (view u).1 with q|q
    · rw [q,scaled]
      exact (sumTest 0 2 (by decide) true).mpr rfl
    · rw [q,scaled]
      exact (sumTest 0 (-2) (by decide) true).mpr rfl
  rw [same]
  refine ⟨u,z,a,h,d,e,k,g,profile,rfl,seen,matchQ.1,?_,?_,pre,rest⟩
  · rw [matchQ.1]
    exact yes
  · rw [matchQ.1]
    exact ⟨fun r => (answerIff i).mp (r.mp yes),fun l => ⟨fun _ => (answerIff i).mpr l,fun _ => yes⟩⟩

end Seeker.Read246
