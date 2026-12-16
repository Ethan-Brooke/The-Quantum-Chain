/-
APF Foundation Ledger — private research, Seeker 191
name: APFSeeker_the_original_serving_trial_admits_withdrawal_and_recovers_both_starting_phases
title: The served trial admits withdrawal and recovers either starting phase
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: One common preparation from the original service, the returning sign checks, the flag-free four-update restart and matched alternatives. The same first ring is used throughout.
statement: The installed response permits a common ordinary continuation that separates the two initial phases. Under the other update at the same cuts the two B01 classes already agree. Each comparison retains its own entire prefix and both future requirements.
-/
import Theorems.Thm_APFSeeker_opposite_sign_readings_follow_withdrawal_before_the_fourth_update
import Theorems.Thm_APFSeeker_the_original_and_wider_words_lose_the_opposite_preparations_at_different_times
import Theorems.Thm_APFSeeker_the_same_four_update_knock_recovers_the_original_continuation_class
import Theorems.Thm_APFSeeker_the_whole_pulse_keeps_a_place_record_and_the_low_steps_start_unsettled
import Theorems.Thm_APFSeeker_the_first_sign_survives_exactly_when_every_original_contact_is_present

set_option autoImplicit false

namespace Seeker.Withdraw191

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Interface149 (Phase input eight)
open Seeker.Split150 (pre tick)
open Seeker.Timed150 (j)
open Seeker.Trace150 (cut expected)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Prepare150 (knocks reached atPhase)
open Seeker.Knock132 (after)
open Seeker.Return (satisfies)
open APFPaper5.K1.SideAndRing (held knock)

open Seeker.Time185
open APFOne.TurnWriter
open Seeker.Return (cls)
open APFOccupant.OnTheOriginal (Obj profileReading)
open APFMark.Inside (twoModulators Wire)
open APFMark.Wired
open Seeker.Held094 (memory94 setWord94 decode94)
open Seeker.Cells151 (residual readCell)

open Seeker.Origin188 (Gates answer op run turn)
open Seeker.Split150 (feedback)

open APFSib.EightMarks (Net HalfTurn inputAt e4Net valueOf)

open Seeker.Origin188 (probeAt prefixAt result commands inspect)
open Seeker.Source190 (predict ordinary drawing possible Row)


open Seeker.Sign189 (finish words)

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    ∃ n : Fin 4, ∀ b : Bool,
      let s := reached 0 n.val home
      let t := result s oppositeStart
      let w := startLeg 0 n.val
      let v := w.append (commands oppositeStart)
      let short := commands (pulse 2)
      let alt := words (pulse 2)
      let high := Erase151.bare 0 4
      let r := result s (pulse 2)
      let z := result t (pulse 2)
      HeldGrid138.OriginalRun C hr b 0 ∧
      Complete C hr b w s ∧ atPhase 0 s 0 ∧ Complete C hr b v t ∧ atPhase 0 t 2 ∧
      (∀ i ≤ 3, Complete C hr b (observe (releaseAt w 1) i) (result s (pulse i))) ∧
      (let p := (observe (releaseAt w 1) 3).append (.single (tick 0))
       Complete C hr b p (result s (pulse 4)) ∧ charge (p.append inspect) = keys ∧
       ¬ InClass C gTwo (launch b) ⟨gTwo,p.append inspect⟩) ∧
      (∀ i : ℕ, 1 ≤ i ∧ i < 4 →
        let d := (releaseAt w i).append (commands (waitLow 2))
        Complete C hr b d (result (off s i) (waitLow 2)) ∧
        (InClass C gTwo (launch b) ⟨gTwo,d.append inspect⟩ ↔ i ≤ 2)) ∧
      (∀ k : ℕ, (cls C (result s (pulse k)) = cls C (result t (pulse k)) ↔ 4 ≤ k) ∧
        (cls C (finish s (pulse k)) = cls C (finish t (pulse k)) ↔ 2 ≤ k)) ∧
      Complete C hr b (w.append short) r ∧ Complete C hr b (v.append short) z ∧
      joined C hr b ((w.append short).append high) (w.append high)
        (cut 0 r 4) (cut 0 s 4) ∧
      joined C hr b ((v.append short).append high) (v.append high)
        (cut 0 z 4) (cut 0 t 4) ∧
      Complete C hr b (((w.append short).append high).append inspect) (cut 0 r 4) ∧
      ¬ InClass C gTwo (launch b) ⟨gTwo,((v.append short).append high).append inspect⟩ ∧
      joined C hr b (w.append alt) (v.append alt) (finish s (pulse 2)) (finish t (pulse 2)) := by
  obtain ⟨n,go⟩ := Origin188.named C hc hr
  refine ⟨n,?_⟩
  intro b
  let s := reached 0 n.val home
  let w := startLeg 0 n.val
  obtain ⟨base,cost,hp,_⟩ := go b
  have lit := drawn 0 n.val
  obtain ⟨a,l,e,_⟩ := prepare C hr b w s cost lit hp
  obtain ⟨serial,failed⟩ := monitored C hr b w s cost lit hp
  obtain ⟨x,first,_,left⟩ := resume C hr b w s cost lit 0 (Or.inl rfl) hp
  obtain ⟨y,second,_,right⟩ := resume C hr b _ _ a l 2 (Or.inr rfl) e
  have on := (congrFun (congrArg Prod.snd first) 3).trans
    (show eight (0+1) 3 = true by decide +kernel)
  have dark := (congrFun (congrArg Prod.snd second) 3).trans
    (show eight (2+1) 3 = false by decide +kernel)
  obtain ⟨yes,_,no,_⟩ := separates C hr b _ _ _ _ left.1 right.1 on dark
  refine ⟨base,cost,hp,a,e,serial,failed,?_,?_,x,y,left,right,yes,no,
    (wideWindow C hr b w s cost lit hp 2).2.2.2 le_rfl⟩
  · intro i hi
    obtain ⟨_,_,_,out,_,_,test,_⟩ := duration C hr b w s cost lit hp i hi
    exact ⟨out,test⟩
  · intro k
    obtain ⟨_,_,before,afterK⟩ := originalWindow C hr b w s cost lit hp k
    obtain ⟨_,_,before',afterK'⟩ := wideWindow C hr b w s cost lit hp k
    exact ⟨⟨fun eq => Nat.le_of_not_lt (fun h => (before h).2.2.2 eq),
        fun h => (afterK h).2.2.1⟩,
      ⟨fun eq => Nat.le_of_not_lt (fun h => (before' h).2.2.2 eq),
        fun h => (afterK' h).2.2.1⟩⟩

end Seeker.Withdraw191
