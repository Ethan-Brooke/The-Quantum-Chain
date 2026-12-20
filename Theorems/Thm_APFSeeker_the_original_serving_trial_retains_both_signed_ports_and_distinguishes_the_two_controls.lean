/-
APF Foundation Ledger — private research, Seeker 317
name: APFSeeker_the_original_serving_trial_retains_both_signed_ports_and_distinguishes_the_two_controls
title: One original B06 service reaches a raw meeting and reads both results on the same paid history
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 231 and 231A, 232, 233, 261, 307, Sib 626 and master 36ec144.
statement: One original B06 service reaches a raw meeting and reads both results on the same paid history. The original world is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_raw_four_corner_sum_and_the_actual_top_block_have_a_rank_obstruction_before_folding
import Theorems.Thm_APFSeeker_the_same_reached_arrays_cancel_in_opposite_ports_under_the_two_candidate_readings
import Theorems.Thm_APFSeeker_a_true_sign_reversal_blocks_the_sum_and_passes_the_difference_at_the_same_whole_bill

set_option autoImplicit false

namespace Seeker.Meet317

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)

open APFSib.JointSheets Seeker.Knock132

open Seeker.Sheet222
open Seeker.Self232
open Seeker.Keep233
open APFMark.Inside (signZ drawCell knockFirstWire knockSecondWire)
open Seeker.Test231

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

theorem experiment (p : paid C hr x w s) :
    let A := joint s.2
    let t := last s
    Persistence307.paid C hr x (run w false true) t ∧
    t.1 = s.1 ∧
    port t false = A + twice A ∧ port t true = A - twice A ∧
    minor (port t false) = 4 ∧ minor (port t true) = -4 ∧
    block (port t false) = Mixed231.join (block A)
      (APFOccupant.TwoOccupants.knockA (APFOccupant.TwoOccupants.knockB (block A))) ∧
    (∀ d, lit t d = true) ∧
    (∀ a b, InClass C gTwo x ⟨gTwo,run w a b⟩ ↔ a ≠ b) ∧
    (∀ k, Persistence307.paid C hr x ((viewed w k k).append (read false))
       (seen false (marked k k s))) ∧
    (¬ InClass C gTwo x ⟨gTwo,(opposition w).append (read false)⟩) ∧
    Persistence307.paid C hr x ((opposition w).append (read true)) (seen true (opposed s)) := by
  intro A t
  obtain ⟨l,r,a,b⟩ := retain s p.2.2.1.2.2
  obtain ⟨_,_,_,no,yes⟩ := inverted p
  refine ⟨(serial p false true).2.2 (by decide),rfl,l,r,a,b,?_,?_,
    fun u v => (serial p u v).2.1,fun k => (serial p k k).1,no,yes⟩
  · exact (congrArg block l).trans (asSum A)
  · intro d
    have store : lit t d = lit (marked false true s) d :=
      ((readPreserves _ true d).2.1).trans (readPreserves _ false d).2.1
    rw [store]
    obtain ⟨f,g⟩ := answers false true s p.2.2.1.2.2
    cases d
    · exact f
    · exact g

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    let x := start site b named83
    let s := afterService89 named83
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧ InClass C gTwo x sameWord.val ∧
    Executes step Coupling.trial x (flatFinish named83) ∧
    step gTwo gTwo (writer site) (flatCut b named83) (flatWrite named83) ∧
    cls C (flatWrite named83) = (alignTwo C hr site).carrier ∧
    Executes step (pKeepTwo site).val.2 (flatWrite named83) (flatFinish named83) ∧
    satisfies C hr (flatFinish named83) ∧
    Executes step Load084.sweep84 (flatFinish named83) s ∧ charge Load084.sweep84 = ∅ ∧
    paid C hr x serveThenSettle89 s ∧
    ∀ a b : Signs, ∃ (w : Local) (z : Room),
      paid C hr x w z ∧ z.1 = s.1 ∧ signAt z 0 = a ∧ signAt z 1 = b ∧
      limbs (banks false true z) 0 = joint z.2 ∧
      limbs (banks false true z) 1 = twice (joint z.2) ∧
      Persistence307.paid C hr x (run w false true) (last z) ∧
      (∀ d, lit (last z) d = true) ∧
      port (last z) false = joint z.2 + twice (joint z.2) ∧
      port (last z) true = joint z.2 - twice (joint z.2) ∧
      (∀ i j, InClass C gTwo x ⟨gTwo,run w i j⟩ ↔ i ≠ j) ∧
      (¬ InClass C gTwo x ⟨gTwo,(opposition w).append (read false)⟩) ∧
      Persistence307.paid C hr x ((opposition w).append (read true)) (seen true (opposed z)) := by
  intro x s
  obtain ⟨owner,mem,eq,ad,e,writ,cl,keeper,task,sweep,free,p⟩ := launch C hc hr b
  refine ⟨owner,mem,eq,ad,e,writ,cl,keeper,task,sweep,free,p,?_⟩
  intro u v
  obtain ⟨w,z,t,g,i,j,_⟩ := sixteen p u v
  obtain ⟨f,k⟩ := together false true z t.2.2.1.2.2
  obtain ⟨runZ,_,l,r,_,_,_,litZ,iffZ,_,off,onZ⟩ := experiment t
  exact ⟨w,z,t,g,i,j,f,k,runZ,litZ,l,r,iffZ,off,onZ⟩

end Seeker.Meet317
