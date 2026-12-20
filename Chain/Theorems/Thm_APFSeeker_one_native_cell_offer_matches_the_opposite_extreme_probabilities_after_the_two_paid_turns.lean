/-
APF Foundation Ledger — private research, Seeker 312
name: APFSeeker_one_native_cell_offer_matches_the_opposite_extreme_probabilities_after_the_two_paid_turns
title: The same paid cell question agrees with the two extreme responses on the prepared turns
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, master 35114ec.
statement: The same paid cell question agrees with the two extreme responses on the prepared turns. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_complex_measurement_law_is_normalized_and_the_quarter_phase_test_separates_the_two_turns
import Theorems.Thm_APFSeeker_every_integer_tally_measurement_only_counts_the_two_selected_coordinates_on_the_actual_pair
import Theorems.Thm_APFSeeker_the_unchanged_original_service_and_a_complete_reversible_paid_contact_have_three_keys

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


theorem probePaid {C : NNReal} (hc : 1 ≤ C) {hr : Respects C} {x s : Room}
    {v : Word Fr gTwo gTwo} (q : paid C hr x v s) (j : Fin 18)
    (good : value (s.2.2 j) = true) :
    ∃ z, Persistence307.paid C hr x (v.append (cellTest90 j)) z := by
  obtain ⟨_,key⟩ := atCut q.1 q.2.1 (by rw [q.2.2.2.1]) j
  obtain ⟨z,test⟩ := ((cellTestRuns90 C s j).mpr good).1
  have run := (executes_append step v (cellTest90 j) x z).mpr ⟨s,q.1,test⟩
  have agree : ReturnTest.agrees (g := gTwo) z s := by
    obtain ⟨u,⟨_,hu⟩,r,⟨allowed,hr'⟩,last⟩ := test
    subst z
    subst r
    subst u
    refine ⟨rfl,fun i => ?_,fun k => ?_⟩
    · exact allowed.trans (q.2.2.1.2.1 i).symm
    · exact congrArg value
        (APFMark.Inside.a_cell_off_the_list_drawn_is_that_cell twoModulators.dims s.2 k)
  have eq : cls C z = cls C s := Quot.sound (ReturnTest.agree_gives_same_profile C z s agree)
  refine ⟨z,Persistence307.budget hc hr run ?_ (key.trans q.2.2.2.1)⟩
  intro t ht
  rw [eq]
  exact q.2.2.1.1 t ht

theorem tested {C : NNReal} (hc : 1 ≤ C) {hr : Respects C} {x s : Room}
    {v : Word Fr gTwo gTwo} (q : paid C hr x v s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false))
    (turn : ∀ j : Fin 2, paid C hr x (v.append (nativeWord j)) (after j s)) :
    let a := v.append (nativeWord 0)
    let b := v.append (nativeWord 1)
    chance s phaseTest = 1/2 ∧ chance (after 0 s) phaseTest = 1 ∧
    chance (after 1 s) phaseTest = 0 ∧
    (∃ z, Persistence307.paid C hr x (a.append (cellTest90 4)) z) ∧
    ¬ remaining C x b ⟨gTwo,cellTest90 4⟩ ∧
    remaining C x a ≠ remaining C x b ∧
    ∀ (u : List (RMove 2)) (M : TalMs 2) (i : Fin M.1),
      (tallyFragment 2).weight
        ((tallyProcesses 2).act u ⟨num (after 0 s).2,nonzero _⟩) (M.2.1 i) =
      (tallyFragment 2).weight
        ((tallyProcesses 2).act u ⟨num (after 1 s).2,nonzero _⟩) (M.2.1 i) := by
  intro a b
  have h := q.2.2.1.2.2
  have good : value ((after 0 s).2.2 4) = true := by
    change (signAt (after 0 s) 0).1 = true
    rw [signTurn s h 0,l]
    rfl
  have bad : value ((after 1 s).2.2 4) = false := by
    change (signAt (after 1 s) 0).1 = false
    rw [signOther s 1 0 (by decide),l]
  have pb := turn 1
  have no : ¬ remaining C x b ⟨gTwo,cellTest90 4⟩ := by
    intro e
    exact Bool.false_ne_true (bad.symm.trans ((atCut pb.1 pb.2.1 (by rw [pb.2.2.2.1]) 4).1.mp e))
  obtain ⟨z,proof⟩ := probePaid hc (turn 0) 4 good
  obtain ⟨half,one,zero⟩ := afterSigns s h l r
  refine ⟨half,one,zero,⟨z,proof⟩,no,?_,?_⟩
  · intro same
    exact no ((Iff.of_eq (congrFun same ⟨gTwo,cellTest90 4⟩)).mp proof.2.1)
  · intro u M i
    exact (fixedOdds (after 0 s) u M i).trans (fixedOdds (after 1 s) u M i).symm

end Seeker.Prediction312
