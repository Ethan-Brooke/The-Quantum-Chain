/-
APF Foundation Ledger — private research, Seeker 282
name: APFSeeker_the_two_original_orders_lose_the_old_answer_on_one_common_step_with_no_new_charge
title: Sib's exact low step on both orders reaches the reference profile with the original whole bill
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 281, Sib OwnSteps and the original joined world, wires, held pair and clock laps on master 92c707b6.
statement: Sib's exact low step on both orders reaches the reference profile with the original whole bill. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_one_fixed_low_setting_on_both_original_orders_settles_the_pair_and_unites_every_paid_future
import Theorems.Thm_APFSeeker_one_paid_feedback_question_detects_a_complete_setting_in_any_list_of_sets_knocks_and_swaps
import Theorems.Thm_APFSeeker_the_original_interrupted_return_is_reversible_but_no_fixed_run_of_knocks_and_swaps_matches_it_on_the_two_orders
import Theorems.Thm_APFSeeker_on_separately_routed_rings_the_common_knock_alone_characterizes_the_physical_family_on_held_readings

set_option autoImplicit false

namespace Seeker.Setting282

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight input)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (residual readCell)
open Seeker.Frame194 Seeker.Axes277
open APFPaper6
open APFOccupant.RingWordsSpread (RMove)
open APFOccupant.RingWords (knockAtCtx permCtx)
open APFPaper5.K2 (IsAdmittedReverse IsHoldWord)
open APFMark.Inside (twoModulators Wire runWire drawCell sideAt)
open Seeker.Way278 (Distinction)
open Seeker.Contact (Memory)
open Seeker.Source279
open Seeker.Domain089 (context89)
open Seeker.Withdraw191 (joined sameFuture)
open APFSib.MobiusOccupant.OwnSteps (ownStep ownStepCtx)
open Seeker.Split150 (tick)
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

theorem trial {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room}
    (h : served C hr b w s (0,0)) (k : source s = s) (n : ℕ) :
    let z := room101 n s
    let u := leftWord w n
    let v := rightWord w n
    let x := leftEnd s n
    let y := rightEnd s n
    let l := u.append (word low)
    let r := v.append (word low)
    let p := endRoom low x
    let q := endRoom low y
    Distinction C hr b u v x y ∧ residual C x ≠ residual C y ∧
    context89 p.2 = ownStepCtx low (context89 x.2) ∧
    context89 q.2 = ownStepCtx low (context89 y.2) ∧
    served C hr b l p (0,0) ∧ served C hr b r q (0,0) ∧
    joined C hr b l r p q ∧ joined C hr b l (w.append (laps101 n)) p z ∧
    p.2.2 0 ≠ q.2.2 0 ∧ p.2.2 9 ≠ q.2.2 9 ∧
    Complete C hr b (offer l) p ∧ Complete C hr b (offer r) q := by
  obtain ⟨d,plain,_,_⟩ := alternatives h k n
  obtain ⟨l,r,eq,a,c⟩ := merge d
  have base : (leftEnd s n).1 = (room101 n s).1 :=
    Way278.flightEq (mirror (jRoom s)) s (Eq.refl s.1) n
  have g := (execute low (leftEnd s n)).2.2.1.trans base
  exact ⟨d,Way278.receiver d,exactAction low _ d.1.2.1,exactAction low _ d.2.1.2.1,
    l,r,eq,Raw280.equalAtZero l plain g,(different d).1,(different d).2,a,c⟩

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    HeldGrid138.OriginalRun C hr b 0 ∧
    let s := source home
    let w := (startLeg 0 0).append resetWord
    served C hr b w s (0,0) ∧ charge (word low) = ∅ ∧
    ∀ n : ℕ,
      let u := leftWord w n
      let v := rightWord w n
      let x := leftEnd s n
      let y := rightEnd s n
      Distinction C hr b u v x y ∧ residual C x ≠ residual C y ∧
      joined C hr b (u.append (word low)) (v.append (word low))
        (endRoom low x) (endRoom low y) ∧
      ∀ t : List Own281.Move,
        ¬(residual C (Own281.run t x) = residual C (endRoom low x) ∧
          residual C (Own281.run t y) = residual C (endRoom low y)) := by
  obtain ⟨_,base⟩ := originalPair C hc hr
  obtain ⟨first,h⟩ := base b
  have paid0 := resetPaid h
  refine ⟨first,paid0,(execute low home).2.1,?_⟩
  intro n
  have a := trial paid0 (Source279.fixed home) n
  exact ⟨a.1,a.2.1,(merge a.1).2.2.1,outside a.1⟩

end Seeker.Setting282
