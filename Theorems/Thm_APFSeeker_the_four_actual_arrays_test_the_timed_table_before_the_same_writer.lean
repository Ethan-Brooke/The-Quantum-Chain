/-
APF Foundation Ledger — private research, Seeker 247
name: APFSeeker_the_four_actual_arrays_test_the_timed_table_before_the_same_writer
title: The four prewrite checks on that timed pair retain the whole original task and charge
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, Source242, Past245 and Read246.
statement: The four prewrite checks on that timed pair retain the whole original task and charge. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_one_fixed_prefix_delivers_the_exact_table_if_and_only_if_the_source_sign_agrees

set_option autoImplicit false

namespace Seeker.Timing247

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

theorem acquired (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i : Bool) :
    let p := factors i i
    let s := source m p
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧
    ∃ z : Room,
      let A := joint z.2
      let Y := joint (finish A (twice A) z).2
      let j := unpack A Y
      Executes step timed s (take s) ∧ stable (take s) ∧
      Executes step twiceHere (take s) z ∧ stable z ∧ z.1 = s.1 ∧
      exposed z ∧ Executes step (sample.append (offerAll A)) s (endCheck z) ∧
      (endCheck z).1 = z.1 ∧
      j = APFTwoG.TwoWays.pairOf (toN (native (take s).2)) (toN (native z.2)) ∧
      (∃ n : ℤ × ℤ, (n = (0,2) ∨ n = (0,-2)) ∧ j = jcmul n.1 n.2 (toJ (factors (tag s) (tag s)))) ∧
      (A 0 0 = -1 ↔ tag s = true) ∧
      ((firstOpen true (merge j) ↔ answer p) ↔ tag s = i) ∧
      Executes step (reset.append (FieldLap130.lap false)) (endCheck z) (launch p) ∧
      reaches C hr (launch p) ∧ InClass C gTwo s ⟨gTwo,measured A⟩ ∧
      history C hr s (measured A) (ready (launch p)) keys 3 := by
  intro p s
  obtain ⟨own,pr,word,_⟩ := oldHistory C hc hr i m
  obtain ⟨z,a,b,c,d,g,_,k,u⟩ := sampleLaw s
  have book : ∀ r, z.1.1 r = false := by rw [g]; exact fun _ => rfl
  have grid : z.1.2 = inlet p := congrArg Prod.snd g
  obtain ⟨v,r,t,f,rest⟩ := withChecks C hc hr s (take s) z timed p
    ⟨(oldControl i).1,(oldControl i).2.1⟩ a b c d k book grid
  obtain ⟨num,l,j⟩ := recovered (take s) z b c (tag s) ((u _).mpr rfl)
  have eq : ∀ x y : Bool, (x = true ↔ y = true) ↔ x = y := by decide
  refine ⟨own,pr,word,z,a,b,c,d,g,v,r,t,f.2,num,j,?_,rest⟩
  exact (iff_congr l (answerIff i)).trans (eq _ _)

end Seeker.Timing247
