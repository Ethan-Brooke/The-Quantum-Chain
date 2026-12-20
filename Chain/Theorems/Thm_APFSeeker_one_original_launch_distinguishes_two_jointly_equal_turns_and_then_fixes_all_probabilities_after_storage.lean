/-
APF Foundation Ledger — private research, Seeker 312
name: APFSeeker_one_original_launch_distinguishes_two_jointly_equal_turns_and_then_fixes_all_probabilities_after_storage
title: One original trial distinguishes two turns before storage and equates all subsequent two-ring measurements after storage
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, master 35114ec.
statement: One original trial distinguishes two turns before storage and equates all subsequent two-ring measurements after storage. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_two_identical_initial_signs_are_reached_by_appending_only_actual_turns_to_the_original_service
import Theorems.Thm_APFSeeker_the_common_product_store_equalizes_every_later_two_ring_probability_on_the_full_paid_domain
import Theorems.Thm_APFSeeker_one_native_cell_offer_matches_the_opposite_extreme_probabilities_after_the_two_paid_turns
import Theorems.Thm_APFSeeker_one_and_the_same_paid_profile_can_leave_different_full_objects_and_a_fourth_address_outside_the_budget

set_option autoImplicit false

namespace Seeker.Prediction312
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
open Seeker.Families090 (cellTest90 cellTestRuns90 cellTestKeys90)

open Seeker.Reuse116 (remaining)
open APFSib.OriginalResidual (residual one_residual_stays_one_after_any_further_word)
open APFSib.TheFarEndOnTallies APFSib.K2OnTallies APFOccupant.RingWordsSpread Matrix
open APFSib.K2Readout (state)
open APFOccupant.RingWords (toCN)
open scoped ComplexOrder


theorem named (C : NNReal) (hc : 1 ≤ C) (b : Bool) :
    let hr := respects hc
    let x := start site b named83
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    InClass C gTwo x sameWord.val ∧ Executes step sameWord.val.2 x (flatFinish named83) ∧
    step gTwo gTwo (writer site) (flatCut b named83) (flatWrite named83) ∧
    cls C (flatWrite named83) = (alignTwo C hr site).carrier ∧
    Executes step (pKeepTwo site).val.2 (flatWrite named83) (flatFinish named83) ∧
    satisfies C hr (flatFinish named83) ∧
    paid C hr x serveThenSettle89 (afterService89 named83) ∧
    ∃ (extra : Word Fr gTwo gTwo) (s : Room),
      let v := serveThenSettle89.append extra
      let left := v.append (nativeWord 0)
      let right := v.append (nativeWord 1)
      let a := left.append (storeWord none)
      let d := right.append (storeWord none)
      let y := stored none (after 0 s)
      let z := stored none (after 1 s)
      paid C hr x v s ∧ s.1 = (afterService89 named83).1 ∧
      (∀ j : Fin 2, paid C hr x (v.append (nativeWord j)) (after j s)) ∧
      reading (after 0 s) = reading (after 1 s) ∧
      chance s phaseTest = 1/2 ∧ chance (after 0 s) phaseTest = 1 ∧
      chance (after 1 s) phaseTest = 0 ∧
      (∃ t, Persistence307.paid C hr x (left.append (cellTest90 4)) t) ∧
      ¬ remaining C x right ⟨gTwo,cellTest90 4⟩ ∧
      remaining C x left ≠ remaining C x right ∧
      (∀ (u : List (RMove 2)) (M : TalMs 2) (i : Fin M.1),
        (tallyFragment 2).weight
          ((tallyProcesses 2).act u ⟨num (after 0 s).2,nonzero _⟩) (M.2.1 i) =
        (tallyFragment 2).weight
          ((tallyProcesses 2).act u ⟨num (after 1 s).2,nonzero _⟩) (M.2.1 i)) ∧
      paid C hr x a y ∧ paid C hr x d z ∧ remaining C x a = remaining C x d ∧
      InClass C gTwo y = InClass C gTwo z ∧ chance y = chance z ∧
      ∀ (u : Word Fr gTwo gTwo) (f : Room), Executes step (a.append u) x f →
        InClass C gTwo x ⟨gTwo,a.append u⟩ →
        InClass C gTwo x ⟨gTwo,d.append u⟩ ∧
        ∃ r, Executes step (d.append u) x r ∧ chance f = chance r := by
  intro hr x
  obtain ⟨owner,mem,_,ad,run,write,carrier,keep,task,_,_,p⟩ := launch C hc hr b
  obtain ⟨extra,s,q,g,l,r⟩ := prepare p
  have turn := turnPaid q
  have eq := (equalTurns s q.2.2.1.2.2).1
  obtain ⟨half,one,zero,yes,no,diff,agree⟩ := tested hc q l r turn
  exact ⟨owner,mem,ad,run,write,carrier,keep,task,p,extra,s,q,g,turn,eq,half,one,zero,
    yes,no,diff,agree,joined (turn 0) (turn 1) rfl eq⟩

end Seeker.Prediction312
