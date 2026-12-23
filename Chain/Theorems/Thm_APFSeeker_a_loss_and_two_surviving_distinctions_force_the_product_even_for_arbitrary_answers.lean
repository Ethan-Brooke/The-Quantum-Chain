/-
APF Foundation Ledger — private research, Seeker 318
name: APFSeeker_a_loss_and_two_surviving_distinctions_force_the_product_even_for_arbitrary_answers
title: On held sign pairs the product is equivalent to some loss and two detectable turns for arbitrary stable answers
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 152 and 235, Seeker 317, Sib 546 and 626, master f40a662.
statement: On held sign pairs the product is equivalent to some loss and two detectable turns for arbitrary stable answers. The original B06 world is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_on_the_eight_sign_joints_the_product_has_a_single_nonzero_invisible_displacement
import Theorems.Thm_APFSeeker_the_two_knocks_move_indistinguishable_answers_together_on_all_eight_sign_joints

set_option autoImplicit false

namespace Seeker.Close318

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
open APFMark.Inside (signZ drawCell knockFirstWire knockSecondWire)
open Seeker.Test231
open Seeker.Meet317 Seeker.Loss318

variable {V : Type*} {r : Index → V}

theorem invisible (st : stableAnswers r) (tt : r 0 ≠ r togetherStep)
    (hs : r 0 ≠ r halfStep) (g : Index) (e : r 0 = r g) :
    g = 0 ∨ g = hiddenStep := by
  rcases possible g with h|h|h|h|h
  · exact .inl h
  · exact .inr h
  · exact (tt (h ▸ e)).elim
  · exact (hs (h ▸ e)).elim
  · have moved := shift st e g
    rw [zero_add,h] at moved
    exact (hs (e.trans moved)).elim

theorem signIff (st : stableAnswers r) :
    (∀ g h, r g = r h ↔ productReading (point g) = productReading (point h)) ↔
      ¬ Function.Injective r ∧ r 0 ≠ r togetherStep ∧ r 0 ≠ r halfStep := by
  constructor
  · intro eq
    refine ⟨fun inj => ?_,fun e => ?_,fun e => ?_⟩
    · exact (by decide : (0 : Index) ≠ hiddenStep)
        (inj ((eq _ _).mpr ((products _ _).mpr (.inr (sub_zero _)))))
    · exact (by decide : productReading (point 0) ≠ productReading (point togetherStep))
        ((eq _ _).mp e)
    · exact (by decide : productReading (point 0) ≠ productReading (point halfStep))
        ((eq _ _).mp e)
  · rintro ⟨loss,tt,hs⟩
    have erased : r 0 = r hiddenStep := by
      by_contra live
      apply loss
      intro g h e
      have p := (displace st g h).mp e
      rcases invisible st tt hs _ p with z|z
      · exact (sub_eq_zero.mp z).symm
      · exact (live (z ▸ p)).elim
    intro g h
    rw [products,displace st]
    exact ⟨invisible st tt hs _,fun z => z.elim (fun e => by rw [e]) (fun e => by rw [e,erased])⟩

end Seeker.Close318
