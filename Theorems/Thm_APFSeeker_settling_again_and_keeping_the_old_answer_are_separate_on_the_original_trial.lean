/-
APF Foundation Ledger — private research, Seeker 302
name: APFSeeker_settling_again_and_keeping_the_old_answer_are_separate_on_the_original_trial
title: Recovery on the original trial and the scope of the reverse condition
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Paper 10 v1.26, B02 and B06, master 032eba81 and Seeker 301.
statement: With one original preparation, the two held answers are told apart at the cut. The old intervention and a separate empty-kept intervention both settle again with the full task. Neither admits a reverse.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_existing_keeper_question_and_the_stored_output_separate_at_a_held_cut

set_option autoImplicit false

namespace Seeker.Recovery302
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Domain089 (context89)
open Seeker.Prepare150 (reached)
open Seeker.Time185 (startLeg)
open Seeker.Origin188
open APFOne.ReturnTest APFOne.TurnWriter
open Seeker.Timing299
open APFPaper5.K2 (heldFamily recordedClass)

open Seeker.Record300
open APFMark.Inside (twoModulators Wire)
open APFPaper5.K1.SideAndRing (held)
open Seeker.Split150 (tick)
open APFSib.E4Ring (ofCode)
open Seeker.Interface149 (input eight)
open Seeker.Prepare150 (nextPhase atPhase knocks)

open Seeker.Latch301
open APFPaper1.Enforce
open APFPaper5.K2 (IsAdmittedReverse IsHoldWord KeepsNoRecord)

variable {C : NNReal} {n : Fin 4}

theorem oldBoth (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n)
    (k m : Nat) (hk : 2 ≤ k) (v : Bool) :
    let x := stopped n v k m
    let y := result x erase301
    context89 x.2 0 = fieldAt (pole v) ∧
    Executes step (commands erase301) x y ∧
    Complete C hr b ((historyTo n v k m).append (commands erase301)) y ∧
    context89 y.2 0 = fieldAt 0 ∧ held (context89 y.2 0) := by
  obtain ⟨d,_,e,_⟩ := disturbed hc hr b h k m hk v erase301
  exact ⟨(capture hc hr b h v k m hk).2.2.2.2.1,oldRun hc hr b h k m hk v,d,
    e.trans (Prod.ext rfl (mergedCode v).2),(Latch301.reset hc hr b h v k m hk).2.1⟩

theorem named302 (C : NNReal) (hc : 1 ≤ C) :
    ∃ (hr : Respects C) (n : Fin 4), ready n ∧
      charge (commands erase301) = {inrE gTwo 0} ∧ charge (word recover) = ∅ ∧
      ∀ b, HeldGrid138.OriginalRun C hr b 0 ∧
      Complete C hr b (startLeg 0 n.val) (reached 0 n.val home) ∧
      ∀ k m : Nat, 2 ≤ k →
      let x := fun v => stopped n v k m
      let p := fun v => historyTo n v k m
      let old := fun v => result (x v) erase301
      let y := fun v => stateAt (x v) recover
      let q := fun v => (p v).append (word recover)
      InClass C gTwo (x true) ≠ InClass C gTwo (x false) ∧
      (∀ v, Complete C hr b (p v) (x v) ∧ held (context89 (x v).2 0) ∧
        rawSide (x v) = v ∧
        Complete C hr b ((p v).append (commands erase301)) (old v) ∧
        context89 (old v).2 0 = fieldAt 0 ∧ held (context89 (old v).2 0) ∧
        Complete C hr b (q v) (y v) ∧
        context89 (y v).2 0 = fieldAt 2 ∧ held (context89 (y v).2 0)) ∧
      InClass C gTwo (old true) = InClass C gTwo (old false) ∧
      InClass C gTwo (y true) = InClass C gTwo (y false) ∧
      (∀ {g : Ctx} (w : Word Fr gTwo g),
        InClass C gTwo (launch b) ⟨g,(q true).append w⟩ ↔
        InClass C gTwo (launch b) ⟨g,(q false).append w⟩) ∧
      ∀ w : LocalWord,
        (¬ IsAdmittedReverse (Record := Rec) (Raw := St) (InClass C)
          (fun g a j => j ∈ resource g a) step (commands erase301) w) ∧
        (¬ IsAdmittedReverse (Record := Rec) (Raw := St) (InClass C)
          (fun g a j => j ∈ resource g a) step (word recover) w) := by
  let hr : Respects C := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
  obtain ⟨n,h,initial⟩ := Timing299.start C hc hr
  refine ⟨hr,n,h,oldKey,noneKept recover,?_⟩
  intro b
  refine ⟨(initial b).1,(initial b).2,?_⟩
  intro k m hk x p old y q
  obtain ⟨eq,tail⟩ := sameEnd hc hr b h k m hk
  refine ⟨initialSeparation hc hr b h k m hk,?_,(erasure hc hr b h k m hk).2.1,
    eq,tail,neitherReverse hc hr b h k m hk⟩
  intro v
  obtain ⟨_,_,d,_,_,f,_,_,s,_⟩ := capture hc hr b h v k m hk
  obtain ⟨_,_,a,t,g⟩ := oldBoth hc hr b h k m hk v
  obtain ⟨_,_,r,l,o,_⟩ := settledReturn hc hr b h k m hk v
  exact ⟨d,f,(Timed150.rawGate 0 3 (x v)).symm.trans s,a,t,g,r,o,l⟩

end Seeker.Recovery302
