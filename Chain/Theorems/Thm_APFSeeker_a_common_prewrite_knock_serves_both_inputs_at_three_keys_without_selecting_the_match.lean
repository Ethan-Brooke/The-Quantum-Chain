/-
APF Foundation Ledger — private research, Seeker 243
name: APFSeeker_a_common_prewrite_knock_serves_both_inputs_at_three_keys_without_selecting_the_match
title: The common pre-write knock serves on either input and its complete mark observations cannot select the match
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Knock132 and Seeker 242.
statement: The common pre-write knock serves on either input and its complete mark observations cannot select the match. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_held_signs_turn_before_the_write_and_the_spectator_memory_can_be_restored
import Theorems.Thm_APFSeeker_the_selected_ring_turns_before_the_writer_on_both_incoming_fields
import Theorems.Thm_APFSeeker_both_incoming_fields_serve_the_full_task_with_the_original_word_and_keys

set_option autoImplicit false

namespace Seeker.Raw243

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ gainPair tickFirst tickSecond)
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut zeroGain)
open Seeker.RingTest (D J rev readD)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open APFPaper5.K1.SideAndRing (held)
open APFMark.Inside (signZ twoModulators)
open Seeker.Fork240 Seeker.Source241 Seeker.Source242

theorem undo (k : Fin 2) (s : Room) (h : s.2 = named83) :
    Executes step ((sample k).append reset) s s ∧ charge ((sample k).append reset) ⊆ keys := by
  have a := before k s
  have b := resetRun (sampled k s)
  have e : ((sampled k s).1,named83) = s := Prod.ext a.2.2.1 h.symm
  refine ⟨(executes_append step _ _ _ _).mpr ⟨sampled k s,a.1,?_⟩,?_⟩
  · exact Eq.mp (congrArg (fun u : Room => Executes step reset (sampled k s) u) e) b.1
  · rw [charge_append]
    exact Finset.union_subset a.2.1 b.2

theorem leadRun (C : NNReal) (k : Fin 2) (i j : Bool) :
    Executes step (lead k) (earlier i j) (focused i j) ∧ charge (lead k) ⊆ keys := by
  obtain ⟨e,h⟩ := undo k (earlier i j) rfl
  obtain ⟨c,f,_⟩ := focus C (cross i j)
  refine ⟨(executes_append step ((sample k).append reset) (FieldLap130.lap false) _ _).mpr
    ⟨earlier i j,e,f⟩,?_⟩
  rw [lead,charge_append,c,Finset.union_empty]
  exact h

theorem named243 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (k : Fin 2) (i j : Bool) :
    let s := earlier i j
    let y := focused i j
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧
    Executes step (lead k) s y ∧
    InClass C gTwo y sameWord.val ∧ history C hr y Coupling.trial (ready y) keys 3 ∧
    step gTwo gTwo (TurnWriter.writer site) (Match128.six y) (written y) ∧
    (Return.cls C (written y) = (alignTwo C hr site).carrier ↔ i = j) ∧
    InClass C gTwo s ⟨gTwo,whole k⟩ ∧ history C hr s (whole k) (ready y) keys 3 := by
  intro s y
  obtain ⟨member,proto,wid,_⟩ := named241 C hc hr true k
  obtain ⟨e,c⟩ := leadRun C k i j
  obtain ⟨a,h,w,iffEq⟩ := service C hc hr i j
  exact ⟨member,proto,wid,e,a,h,w,iffEq,includingPrefix C hc hr i j (lead k) e c⟩

theorem noMarkLaw (k : Fin 2) (p : Memory → Memory → Prop) :
    ¬ ∀ i j, p (Return.settled (earlier i j)).2 (sampled k (earlier i j)).2 ↔ i = j := by
  intro h
  have t := (h true true).mpr rfl
  obtain ⟨a,b⟩ := equalMarks k (earlier true true) (earlier false true) rfl
  rw [a,b] at t
  exact Bool.false_ne_true ((h false true).mp t)

end Seeker.Raw243
