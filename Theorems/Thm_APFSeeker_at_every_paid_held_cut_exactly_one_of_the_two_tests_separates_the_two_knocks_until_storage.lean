/-
APF Foundation Ledger — private research, Seeker 311
name: APFSeeker_at_every_paid_held_cut_exactly_one_of_the_two_tests_separates_the_two_knocks_until_storage
title: Exactly one of the two paid questions separates the two knocks at every live cut until storage
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, compact 097, 222–233, 307, Sib 618, master 35114ec.
statement: Exactly one of the two paid questions separates the two knocks at every live cut until storage. The original world is supplied. Current presentations do not change a past launch.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_on_one_grid_the_joint_product_and_two_paid_cell_answers_determine_every_future_in_both_directions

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

theorem splits {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}
    (p : paid C hr x w s) :
    let left := w.append (nativeWord 0)
    let right := w.append (nativeWord 1)
    ((probe C x left 4 ↔ probe C x right 4) ↔ (signAt s 0).1 ≠ (signAt s 0).2) ∧
    ((probe C x left 8 ↔ probe C x right 8) ↔ (signAt s 0).1 = (signAt s 0).2) ∧
    future C x left ≠ future C x right := by
  intro left right
  have a := turnPaid p 0
  have b := turnPaid p 1
  have step0 := signTurn s p.2.2.1.2.2 0
  have step1 := signOther s 1 0 (by decide)
  have split :
      ((probe C x left 4 ↔ probe C x right 4) ↔ (signAt s 0).1 ≠ (signAt s 0).2) ∧
      ((probe C x left 8 ↔ probe C x right 8) ↔ (signAt s 0).1 = (signAt s 0).2) := by
    unfold left right
    rw [(asked a).1,(asked b).1,(asked a).2,(asked b).2,step0,step1]
    exact (by decide +kernel : ∀ u : Signs,
      (((spin u).1 = true ↔ u.1 = true) ↔ u.1 ≠ u.2) ∧
      (((spin u).2 = true ↔ u.2 = true) ↔ u.1 = u.2)) (signAt s 0)
  refine ⟨split.1,split.2,fun e => ?_⟩
  have z := ((complete a b rfl).mp e).2
  exact split.1.mp z.1 (split.2.mp z.2)

theorem beforeAfter {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}
    (p : paid C hr x w s) :
    let t := fun j => w.append (nativeWord j)
    let v := fun j => (t j).append (storeWord none)
    (∀ j, paid C hr x (t j) (after j s)) ∧
    (∀ j, paid C hr x (v j) (stored none (after j s))) ∧
    reading (after 0 s) = reading (after 1 s) ∧
    future C x (t 0) ≠ future C x (t 1) ∧ future C x (v 0) = future C x (v 1) := by
  intro t v
  have a := turnPaid p 0
  have b := turnPaid p 1
  have e := (equalTurns s p.2.2.1.2.2).1
  refine ⟨turnPaid p,fun j => (fixedPaid (turnPaid p j)).1,e,(splits p).2.2,?_⟩
  funext k u
  exact propext ((quotient a b rfl).mpr e k u)

/-- Neither question can be omitted, even from one fixed paid launch. -/
theorem bothNeeded {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}
    (p : paid C hr x w s) (b : Bool) :
    ∃ (v : Local) (z : Room), paid C hr x v z ∧ z.1 = s.1 ∧
      (∀ j, paid C hr x (v.append (nativeWord j)) (after j z)) ∧
      reading (after 0 z) = reading (after 1 z) ∧
      (probe C x (v.append (nativeWord 0)) (if b then 4 else 8) ↔
       probe C x (v.append (nativeWord 1)) (if b then 4 else 8)) ∧
      future C x (v.append (nativeWord 0)) ≠ future C x (v.append (nativeWord 1)) := by
  obtain ⟨v,z,r,g,l,_,a⟩ := sixteen p (false,b) (false,false)
  have h := splits r
  refine ⟨v,z,r,g,a,(equalTurns z r.2.2.1.2.2).1,?_,h.2.2⟩
  cases b
  · exact h.2.1.mpr (by rw [l])
  · exact h.1.mpr (by rw [l]; decide)

end Seeker.Product311
