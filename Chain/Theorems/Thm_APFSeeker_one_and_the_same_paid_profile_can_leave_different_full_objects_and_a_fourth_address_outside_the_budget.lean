/-
APF Foundation Ledger — private research, Seeker 312
name: APFSeeker_one_and_the_same_paid_profile_can_leave_different_full_objects_and_a_fourth_address_outside_the_budget
title: At the original three addresses the spent profile can merge two different full B01 objects
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, master 35114ec.
statement: At the original three addresses the spent profile can merge two different full B01 objects. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_full_history_predictor_fixes_the_two_original_ring_contexts_after_every_common_paid_return
import Theorems.Thm_APFOne_in_the_one_world_each_distinction_is_fixed_by_what_can_follow_and_a_word_that_keeps_no_record_changes_no_record_of_the_grid_no_side_of_the_marks_and_no_distinction
import Theorems.Thm_APFSeeker_every_three_key_test_agrees_on_the_named_trial_at_all_flight_lengths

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
open Seeker.Reuse116 (finish prefixWord)
open Seeker.Radius102 (probeKey test)
open Seeker.Record119 (read bit)
open APFPaper6.TurnRule3 (V3)
open APFSib.Place (stateAt toC makingM)

/-- The respect condition on original distinctions is already supplied. -/
theorem respects {C : NNReal} (hc : 1 ≤ C) : Respects C :=
  each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc

theorem separated (C : NNReal) (hc : 1 ≤ C) (side b : Bool) (m : Memory) :
    let hr := respects hc
    let x := start site side m
    let y := flatFinish m
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    InClass C gTwo x sameWord.val ∧ Executes step sameWord.val.2 x y ∧ satisfies C hr y ∧
    (∀ r, Executes step (prefixWord b r) x (finish b r y) ∧
      InClass C gTwo x ⟨gTwo,prefixWord b r⟩ ∧ satisfies C hr (finish b r y) ∧
      charge (prefixWord b r) = keys ∧ (∀ ε, bill86 ε (prefixWord b r) = 3*ε) ∧
      ∀ {t : Ctx} (u : Word Fr gTwo t),
        InClass C gTwo x ⟨t,(prefixWord b r).append u⟩ ↔
        (∃ v, Executes step u (finish b r y) v) ∧ calibration gTwo (keys ∪ charge u) ≤ cap C gTwo) ∧
    InClass C gTwo (finish b .recover y) ≠ InClass C gTwo (finish b .onward y) ∧
    (remaining C x (prefixWord b .recover) = remaining C x (prefixWord b .onward) ↔
      cap C gTwo < 4) ∧
    ∃ q p : V3, let k := probeKey .first q
      let hist := ((prefixWord b .onward).append (test .first q)).append (read q)
      let out := finish b .onward y
      let back := finish b .recover y
      k ∉ keys ∧ stateAt (toC (out.1.2 p q)) (makingM false true) = 1 ∧
      back.1.2 p q = APFPaper6.TwoWaysGrid.zeroJ ∧
      stateAt (toC (back.1.2 p q)) (makingM false true) = 0 ∧
      (¬ ∃ z, Executes step (test .first q) back z) ∧
      charge hist = insert k keys ∧ (∀ ε, bill86 ε hist = 4*ε) ∧
      (InClass C gTwo x ⟨gTwo,hist⟩ ↔ 4 ≤ cap C gTwo) ∧
      ∃ z, Executes step hist x z ∧ bit q z = true ∧ Executes step (read q) z z ∧
        satisfies C hr z ∧ ∀ {u : Ctx} (w : Word Fr gTwo u),
        InClass C gTwo x ⟨u,hist.append w⟩ ↔
          (∃ v, Executes step w z v) ∧ calibration gTwo (insert k keys ∪ charge w) ≤ cap C gTwo := by
  intro hr x y
  obtain ⟨a,c,d,f,g,both,diff,_,_,eq⟩ := Service118.named118 C hc hr side b m
  obtain ⟨_,_,_,_,_,_,q,_,fresh,_,_,⟨p,hp,_⟩,zero,no,hk,price,ad,z,_,_,exec,one,rd,met,guard⟩ :=
    Field121.named121 C hc hr side b m
  exact ⟨a,c,d,f,g,both,diff,eq,q,p,fresh,hp,(zero p).1,(zero p).2.1,
    no,hk,price,ad,z,exec,one,rd,met,guard⟩

theorem atThree (side b : Bool) (m : Memory) :
    let x := start site side m
    let y := flatFinish m
    cap 1 gTwo = 3 ∧
    remaining 1 x (prefixWord b .recover) = remaining 1 x (prefixWord b .onward) ∧
    InClass 1 gTwo (finish b .recover y) ≠ InClass 1 gTwo (finish b .onward y) := by
  intro x y
  have price : cap 1 gTwo = 3 := by
    change (1 : NNReal) + (↑(2 : ℕ) : NNReal) = 3
    norm_num
  obtain ⟨_,_,_,_,_,_,diff,eq,_⟩ := separated 1 le_rfl side b m
  exact ⟨price,eq.mpr (by rw [price]; norm_num),diff⟩

end Seeker.Prediction312
