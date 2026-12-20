/-
APF Foundation Ledger — private research, Seeker 311
name: APFSeeker_the_original_paid_launch_has_two_product_preserving_closures_with_opposite_access_to_the_two_signs
title: The same original paid launch admits both a reversible full lap and a product-only storage word
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, compact 097, 222–233, 307, Sib 618, master 35114ec.
statement: The same original paid launch admits both a reversible full lap and a product-only storage word. The original world is supplied. Current presentations do not change a past launch.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_two_paid_cell_tests_at_twelve_preparations_decide_product_only_access_for_every_preserving_closer
import Theorems.Thm_APFSeeker_a_full_round_of_four_knocks_preserves_the_product_and_every_paid_question_from_the_same_prefix

set_option autoImplicit false

namespace Seeker.Product311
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

theorem alternatives {C : NNReal} {hr : Respects C} {x base : Room} {w : Local}
    (p : paid C hr x w base) :
    closing C hr x base (storeWord none) ∧
    onlyProduct C hr x base (storeWord none) ∧
    closing C hr x base lap ∧ ¬ factors C hr x base lap := by
  refine ⟨?_,?_,?_,?_⟩
  · intro v s q g
    exact ⟨_,(fixedPaid q).1,g,(fixedPaid q).2⟩
  · intro v z s t l r g f
    have iff := quotient l r (g.trans f.symm)
    constructor
    · intro h
      exact iff.mp (fun k u => Iff.of_eq (congrFun (congrFun h k) u))
    · intro h
      funext k u
      exact propext (iff.mpr h k u)
  · intro v s q g
    exact ⟨_,(lapPaid q).1,g,(lapPaid q).2.1⟩
  · intro h
    have a := turnPaid p 0
    have b := turnPaid p 1
    have e := h _ _ _ _ a b rfl rfl (equalTurns base p.2.2.1.2.2).1
    exact (splits p).2.2 ((lapPaid a).2.2.symm.trans (e.trans (lapPaid b).2.2))

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    let x := start site b named83
    let z := afterService89 named83
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    InClass C gTwo x sameWord.val ∧
    step gTwo gTwo (writer site) (flatCut b named83) (flatWrite named83) ∧
    cls C (flatWrite named83) = (alignTwo C hr site).carrier ∧
    Executes step (pKeepTwo site).val.2 (flatWrite named83) (flatFinish named83) ∧
    satisfies C hr (flatFinish named83) ∧ paid C hr x serveThenSettle89 z ∧
    closing C hr x z (storeWord none) ∧ onlyProduct C hr x z (storeWord none) ∧
    closing C hr x z lap ∧ ¬ factors C hr x z lap := by
  intro x z
  obtain ⟨owner,mem,_,ad,_,write,carrier,keep,task,_,_,p⟩ := launch C hc hr b
  exact ⟨owner,mem,ad,write,carrier,keep,task,p,alternatives p⟩

end Seeker.Product311
