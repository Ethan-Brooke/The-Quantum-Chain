/-
APF Foundation Ledger — private research, Seeker 247
name: APFSeeker_one_fixed_prefix_delivers_the_exact_table_if_and_only_if_the_source_sign_agrees
title: The original incoming table is matched up to calibration precisely for the indicated source sign
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, Source242, Past245 and Read246.
statement: The original incoming table is matched up to calibration precisely for the indicated source sign. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_relative_heading_requires_one_wait_modulo_four
import Theorems.Thm_APFSeeker_the_captured_sign_selects_a_held_pair_on_one_common_prefix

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

theorem sampleLaw (s : Room) :
    ∃ z : Room, Executes step timed s (take s) ∧ stable (take s) ∧
      Executes step twiceHere (take s) z ∧ stable z ∧ z.1 = s.1 ∧
      Executes step sample s z ∧ charge sample ⊆ keys ∧
      (∀ i : Bool, fitsInput (pairOf (native (take s).2) (native z.2)) i ↔ tag s = i) := by
  obtain ⟨e,k,g,h,a,b⟩ := clock s
  obtain ⟨z,ez,hz,gz,_,q⟩ := twoRun (take s) h
  refine ⟨z,e,h,ez,hz,gz.trans g,(executes_append step timed twiceHere s z).mpr
    ⟨take s,e,ez⟩,?_,?_⟩
  · rw [sample,charge_append]
    exact Finset.union_subset k (twoSteps (take s)).2
  · intro i
    rw [q,a,b]
    exact switchRule _ _ _

theorem recovered (u z : Room) (h : stable u) (e : Executes step twiceHere u z)
    (b : Bool) (p : fitsInput (pairOf (native u.2) (native z.2)) b) :
    let A := joint z.2
    let Y := joint (finish A (twice A) z).2
    let j := unpack A Y
    (∃ n : ℤ × ℤ, (n = (0,2) ∨ n = (0,-2)) ∧ j = jcmul n.1 n.2 (toJ (factors b b))) ∧
    (firstOpen true (merge j) ↔ b = true) ∧ (A 0 0 = -1 ↔ b = true) := by
  have ex : ∃ n : ℤ × ℤ, (n = (0,2) ∨ n = (0,-2)) ∧
      pairOf (native u.2) (native z.2) = CornerScalar.joint n (factors b b) := by
    rcases p with g|g
    · exact ⟨(0,2),Or.inl rfl,g⟩
    · exact ⟨(0,-2),Or.inr rfl,g⟩
  obtain ⟨n,k,r⟩ := ex
  obtain ⟨a,d,c⟩ := window u z h e b n k r
  exact ⟨⟨n,k,a⟩,d.trans (answerIff b),c⟩

end Seeker.Timing247
