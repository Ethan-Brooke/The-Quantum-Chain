/-
APF Foundation Ledger — private research, Seeker 226
name: APFSeeker_the_same_fresh_question_follows_either_pairing_but_no_single_word_realizes_the_switch
title: A common detector reads either assigned launch and no one continuation switches between the two arrivals
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, Sib 559, TrialField140, Trial142, Seeker 225.
statement: A common detector reads either assigned launch and no one continuation switches between the two arrivals. Initial tables and word choices are supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_only_the_matching_guarded_launch_runs_and_the_choice_of_pairing_can_be_reversed

set_option autoImplicit false

namespace Seeker.Switch226

open LawsOfForm APFPaper1.Continuation APFPaper6 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open APFMark.Inside (Wire runWire twoModulators)
open Seeker.Knock132 (after afterMem nativeWord)
open Seeker.Homes223 (base setup ready full)
open Seeker.Held094 (memory94)
open Seeker.Dispatch (keys Room)
open Seeker.Domain089 (context89)
open Seeker.Pair083 (named83)
open Seeker.Price086 (bill86)
open Seeker.Relative225 (prepare source get seven put move)

open Seeker.Relative225 (price commonStart link choose motion six common arrived fullPut
  fullMove free carried checkCost sevenCount setupCost detect offer)

open Seeker.Relative225 (port eight eightCount)
open Seeker.Derivation (sameWord)
open Seeker.TwoHomes145 (remote)

theorem sameQuestion (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool)
    (k : Fin 2) (a d : Bool) :
    let x := start site b named83
    let w := gated k (selected k) a
    InClass C gTwo x ⟨gTwo,w.append (offer d)⟩ ↔ d = a ∧ 8 ≤ cap C gTwo := by
  intro x w
  obtain ⟨_,_,_,h,_,_,f⟩ := (guarded C hc hr b k (selected k) a).2 rfl
  have cost : calibration gTwo (seven ∪ charge (offer d)) = 8 := by
    rw [offer,checkCost,Finset.union_comm,Finset.singleton_union]
    exact eightCount d
  exact (f (offer d)).trans (and_congr (detect _ a d h) (by rw [cost]))

theorem noOneWord (w : Word Fr gTwo gTwo) {s t : Room} (a : Bool)
    (left : Executes step w (placed 0) s) (right : Executes step w (placed 1) t) :
    ¬ (s.1.2 (port true) remote = arrived a (port true) remote ∧
      t.1.2 (port true) remote = arrived (!a) (port true) remote) := by
  have e := Link226.sameOutput w (x := placed 0) (y := placed 1) rfl left right
  rintro ⟨p,q⟩
  have v := p.symm.trans ((congrArg (fun z : TiedGrid.St => z.2 (port true) remote) e).trans q)
  rw [Relative225.ports,Relative225.ports] at v
  cases a <;> revert v <;> decide

theorem original (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    let x := start site b named83
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    InClass C gTwo x sameWord.val ∧
    (∀ ε, bill86 ε Coupling.trial = 3 * ε) ∧
    ∀ k : Fin 2, ∀ a d : Bool,
      InClass C gTwo x ⟨gTwo,(gated k (selected k) a).append (offer d)⟩ ↔
        d = a ∧ 8 ≤ cap C gTwo := by
  intro x
  obtain ⟨_,member,_,adm,_,_,_,_,_,_,bill⟩ := Homes223.original C hc hr b
  exact ⟨member,adm,bill,sameQuestion C hc hr b⟩

end Seeker.Switch226
