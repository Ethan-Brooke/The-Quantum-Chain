/-
APF Foundation Ledger — private research, Seeker 246
name: APFSeeker_a_calibrated_cut_supplies_the_same_K4_answer_on_one_complete_original_trial
title: An independently calibrated choice of window recovers the row test and the held numerical product on one admitted service
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33 Q4C, K4 row 2272, Seeker 231 and 245, records 196, 198 and 214.
statement: An independently calibrated choice of window recovers the row test and the held numerical product on one admitted service. Original world supplied. Comparisons on the declared cuts only.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_same_row_addition_picks_out_exactly_one_of_the_two_calibrated_earlier_inputs
import Theorems.Thm_APFSeeker_the_entire_four_check_sequence_can_precede_the_original_writer_on_the_same_three_addresses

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

open APFTwoG.TwoWays (firstOpen jcmul)

theorem selectedTrial (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i : Bool) :
    let p := factors i i
    let s := source m p
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧
    ∃ (a b : W) (u z : Room) (n : ℤ × ℤ),
      let A := joint z.2
      let Y := joint (finish A (twice A) z).2
      let j := unpack A Y
      let pre := (a.append twiceHere).append (offerAll A)
      let v := pre.append closeWord
      walk = a.append (twiceHere.append b) ∧ Executes step a s u ∧ stable u ∧
      Executes step twiceHere u z ∧ stable z ∧ z.1 = s.1 ∧
      (n = (0,2) ∨ n = (0,-2)) ∧ exposed z ∧
      j = jcmul n.1 n.2 (toJ p) ∧ j = APFTwoG.TwoWays.pairOf (toN (native u.2)) (toN (native z.2)) ∧
      (firstOpen true (merge j) ↔ answer p) ∧ (A 0 0 = -1 ↔ i = true) ∧
      Executes step pre s (endCheck z) ∧ (endCheck z).1 = z.1 ∧
      Executes step (reset.append (FieldLap130.lap false)) (endCheck z) (launch p) ∧
      reaches C hr (launch p) ∧ InClass C gTwo s ⟨gTwo,v⟩ ∧
      history C hr s v (ready (launch p)) keys 3 := by
  intro p s
  obtain ⟨owner,proto,word,_⟩ := oldHistory C hc hr i m
  obtain ⟨t,a,b,u,z,_,_,k,x,d,y,f,_,r,_,n,sign,q⟩ := rowWitness i m
  have cost := (walkRun s).1
  rw [k,← Word.append_assoc,charge_append] at cost
  have lim := Finset.Subset.trans Finset.subset_union_left cost
  have grid : z.1.2 = inlet p := congrArg Prod.snd r
  have book : ∀ j, z.1.1 j = false := by rw [r]; exact fun _ => rfl
  obtain ⟨l,g,h⟩ := window u z d y i n sign q
  obtain ⟨seen,e,bk,atCut,rest⟩ := withChecks C hc hr s u z a p
    ⟨(oldControl i).1,(oldControl i).2.1⟩ x d y f lim book grid
  exact ⟨owner,proto,word,a,b,u,z,n,k,x,d,y,f,r,sign,seen,l,atCut.2,g,h,e,bk,rest⟩

end Seeker.Read246
