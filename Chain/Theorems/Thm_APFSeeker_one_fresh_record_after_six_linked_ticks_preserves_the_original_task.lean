/-
APF Foundation Ledger — private research, Seeker 226
name: APFSeeker_one_fresh_record_after_six_linked_ticks_preserves_the_original_task
title: The same original task survives six ticks and a positive read at one fresh address
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, Sib 559, TrialField140, Trial142, Seeker 225.
statement: The same original task survives six ticks and a positive read at one fresh address. Initial tables and word choices are supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoLinksAndOneCommonDetectorAfterOriginalService

set_option autoImplicit false

namespace Seeker.Link226

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open APFOne.TubeForm (tubeFormLinks)
open APFSib.Undoing (nudgedTube)
open Seeker.TrialField140 (liftRoom setFirst)
open Seeker.Trial142 (served reached context flight)
open Seeker.Pair083 (named83)
open Seeker.Dispatch (keys)
open Seeker.Price086 (bill86)
open APFPaper6.TwoWaysGrid (JField zeroJ)

theorem cost : charge check = {addr} ∧ addr ∉ keys ∧ calibration gTwo paid = 4 := by
  have fresh : addr ∉ keys := by
    rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
    simp [addr,bit,inlE,inrE,TiedGrid.wayRec,TiedGrid.pairRec]
  refine ⟨?_,fresh,?_⟩
  · simp [check,charge,mk,rd,Word.single,keptByFragments,keptFrag,TiedGrid.kf,addr,bit,inlE]
  · have old := ServingMotion.exact_bill site
    change (keys.card : NNReal) = 3 at old
    change (((insert addr keys).card : Nat) : NNReal) = 4
    rw [Finset.card_insert_of_notMem fresh,Nat.cast_add,old]
    norm_num

theorem task (C : NNReal) (hr : Respects C) (x y : St gTwo) (h : Return.satisfies C hr x)
    (a : y.1.1 (TiedGrid.pairRec (0,0) site false) = x.1.1 (TiedGrid.pairRec (0,0) site false))
    (m : y.2 = x.2) : Return.satisfies C hr y := by
  intro t ht
  have ok := h t ht
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
  change d.val x = true at ok
  change d.val y = true
  rcases Finset.mem_insert.mp hd with e | rest
  · subst d
    exact a.trans ok
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp rest
    change APFMark.Inside.sideAt _ _ j y.2 = true
    rw [m]
    exact ok

theorem saved (C : NNReal) (hr : Respects C) (x : St gTwo) (s : StQ gTwo)
    (h : Return.satisfies C hr x) (b : s.1.1.1 = x.1.1) (m : s.2 = x.2) :
    let z := actQO mk s
    z.1.1.1 bit = true ∧ Executes stepQO (Word.single rd) z z ∧
    Return.satisfies C hr (s.1.1,s.2) ∧ Return.satisfies C hr (z.1.1,z.2) := by
  intro z
  have on : z.1.1.1 bit = true := by
    change Function.update s.1.1.1 bit true bit = true
    exact Function.update_self ..
  refine ⟨on,⟨z,⟨on,rfl⟩,rfl⟩,task C hr x (s.1.1,s.2) h (congrFun b _) m,
    task C hr x (z.1.1,z.2) h ?_ m⟩
  change Function.update s.1.1.1 bit true (TiedGrid.pairRec (0,0) site false) = _
  rw [Function.update_of_ne (by simp [bit,TiedGrid.pairRec,TiedGrid.wayRec]),b]

theorem originalData (C : NNReal) (hr : Respects C) (b : Bool) (k : Fin 2)
    (service : HeldGrid138.OriginalRun C hr b k) :
    Return.satisfies C hr (served k) ∧ charge (Knock132.wholeWord k) = keys := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,task,_,spent,_,_⟩ := service
  exact ⟨task,spent⟩

end Seeker.Link226
