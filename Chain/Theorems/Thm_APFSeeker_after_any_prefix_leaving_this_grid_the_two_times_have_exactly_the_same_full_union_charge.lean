/-
APF Foundation Ledger — private research, Seeker 256
name: APFSeeker_after_any_prefix_leaving_this_grid_the_two_times_have_exactly_the_same_full_union_charge
title: All prefixes reaching this grid leave both service times with the same calibrated union and full task
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Timing247, Contact249 and Arrival255.
statement: All prefixes reaching this grid leave both service times with the same calibrated union and full task. Original supplied world. Comparison before service, no controller or schedule axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_every_mark_memory_allows_the_original_resume_word_to_reach_the_same_reset_at_a_fixed_grid
import Theorems.Thm_APFSeeker_the_original_writer_and_full_history_survive_at_both_times_from_one_captured_room

set_option autoImplicit false

namespace Seeker.Start256

open APFPaper1.Continuation APFPaper6 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.RingTest (D rev)
open Seeker.Five097 (canonical97)
open Seeker.Fork240 (ready history)
open Seeker.Source241 (reaches)
open Seeker.Knock132 (nativeWord)
open Seeker.Past245
open Seeker.Read246
open Seeker.Timing247 (onset captured observe tag enter)
open Seeker.Contact249
open Seeker.Origin248 (entrance earlierSign)
open Seeker.Ancestry250 (cutAt high)
open Seeker.Arrival255

theorem transportGrid (x y : Room) (i : Bool) (h : x.1 = y.1) :
    (atTime i x).1 = (atTime i y).1 := by
  cases i
  · exact gridOnly h
  · exact h

theorem joinWord (p : W) (i : Bool) :
    longer p i =
    (p.append ((pause i).append (remaining.append focusWord))).append Coupling.trial := by
  simp only [longer,resume,closeWord,focusWord,Word.append_assoc]

theorem resumeCost (i : Bool) (p : W) :
    charge (longer p i) = charge p ∪ keys := by
  have c : charge ((pause i).append (remaining.append focusWord)) ⊆ keys := by
    rw [charge_append,charge_append,(clocks (src Pair083.named83) i).1,Finset.empty_union]
    exact Finset.union_subset (restAt (src Pair083.named83)).2 focusCost
  rw [joinWord,charge_append,charge_append,Coupling.cost.2.1,Finset.union_assoc,
    Finset.union_eq_right.mpr c]

theorem allBills (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i : Bool)
    (p : W) (x y : Room) (exec : Executes step p x y) (h : y.1 = (src m).1) :
    let s := atTime i (src m)
    let spent := charge p ∪ keys
    ∃ a : Room, Executes step focusWord (endRow s) a ∧
      Executes step ((pause i).append (remaining.append focusWord)) y a ∧
      reaches C hr a ∧ history C hr x (longer p i) (ready a) spent (calibration gTwo spent) := by
  intro s spent
  obtain ⟨_,_,_,_,_,_,a,k,r,_,_⟩ := plainReceipt C hc hr m i
  have g := transportGrid y (src m) i h
  have t := refocus (atTime i y) s a g k
  have d := (executes_append step (pause i) _ y a).mpr ⟨_,(clocks y i).2.1,t⟩
  have e : Executes step (longer p i) x (ready a) := by
    rw [joinWord]
    exact (executes_append step _ _ _ _).mpr
      ⟨a,(executes_append step _ _ _ _).mpr ⟨y,exec,d⟩,r.2.1.1⟩
  have k' := resumeCost i p
  exact ⟨a,k,d,r,e,r.2.1.2.1,k',Relative225.price C x _ _ e spent k' _ rfl⟩

end Seeker.Start256
