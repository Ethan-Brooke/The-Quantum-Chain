/-
APF Foundation Ledger — private research, Seeker 280
name: APFSeeker_a_reverse_that_fits_would_preserve_the_old_test_on_the_whole_paid_future
title: An executable return path to the old profiles preserves the earlier answer whenever the whole test fits
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 279 and the original joined world, wires, held pair and clock laps on master 26b12017.
statement: An executable return path to the old profiles preserves the earlier answer whenever the whole test fits. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_one_wire_returns_both_rings_to_the_prepared_reading_and_keeps_no_address_on_any_input

set_option autoImplicit false

namespace Seeker.Raw280

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (residual readCell)
open Seeker.Frame194 Seeker.Axes277
open APFPaper6
open APFMark.Inside (twoModulators Wire runWire drawCell sideAt)
open Seeker.Way278 (Distinction)
open Seeker.Contact (Memory)
open Seeker.Source279
open Seeker.Domain089 (context89)
open Seeker.Withdraw191 (joined sameFuture)
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

variable {C : NNReal} {hr : Respects C} {b : Bool} {u v : LocalWord} {x y : Room}

theorem fit {p : Pair} (h : served C hr b u x p) :
    calibration gTwo keys ≤ cap C gTwo := by
  have hx := h.1.2.1.2
  change calibration gTwo (charge u) ≤ cap C gTwo at hx
  rwa [h.1.2.2.2.1] at hx

/-- Pull the old test back along the proposed reverse. The capacities here
    belong to the original service and the full subsequent experiment. -/
theorem pull (u : LocalWord) (x : Room) (paid : Complete C hr b u x)
    {g : Ctx} (p : Word Fr gTwo g) (q : Word Fr g gTwo) {s : St g} {t : Room}
    (l : Executes step p x s) (r : Executes step q s t)
    (back : residual C t = residual C x) (test : LocalWord)
    (fits : calibration gTwo (keys ∪ charge (p.append (q.append test))) ≤ cap C gTwo)
    (old : calibration gTwo (keys ∪ charge test) ≤ cap C gTwo) :
    InClass C gTwo (launch b) ⟨gTwo,u.append (p.append (q.append test))⟩ ↔
    InClass C gTwo (launch b) ⟨gTwo,u.append test⟩ := by
  rw [paid.2.2.2.2.2 (p.append (q.append test)),paid.2.2.2.2.2 test,
    and_iff_left fits,and_iff_left old,continued p _ l]
  have eq : (∃ z, Executes step (q.append test) s z) ↔ ∃ z, Executes step test t z := by
    constructor
    · rintro ⟨z,h⟩
      obtain ⟨w,e,f⟩ := (executes_append step _ _ _ _).mp h
      have et : t = w := (Pair083.reached83 q r).symm.trans (Pair083.reached83 q e)
      exact ⟨z,et.symm ▸ f⟩
    · rintro ⟨z,h⟩
      exact ⟨z,(executes_append step _ _ _ _).mpr ⟨_,r,h⟩⟩
  rw [eq]
  have h := iff_of_eq (congrFun back ⟨gTwo,test⟩)
  change ((∃ z, Executes step test t z) ∧ calibration gTwo (keys ∪ charge test) ≤ cap C gTwo ↔
    (∃ z, Executes step test x z) ∧ calibration gTwo (keys ∪ charge test) ≤ cap C gTwo) at h
  rwa [and_iff_left old,and_iff_left old] at h

/-- A reverse need only recover the previous paid profiles on these two
    executions. An inverse on the entire state space is stronger. -/
theorem survives (D : Distinction C hr b u v x y)
    {g : Ctx} (p : Word Fr gTwo g) (q : Word Fr g gTwo) {l r : St g} {s t : Room}
    (a : Executes step p x l) (d : Executes step p y r)
    (al : Executes step q l s) (dr : Executes step q r t)
    (bl : residual C s = residual C x) (br : residual C t = residual C y)
    (fits : calibration gTwo (keys ∪ charge (p.append (q.append (readCell (.inr (Timed150.j 0 3)))))) ≤ cap C gTwo) :
    InClass C gTwo (launch b) ⟨gTwo,u.append (p.append (q.append (readCell (.inr (Timed150.j 0 3)))))⟩ ∧
    ¬InClass C gTwo (launch b) ⟨gTwo,v.append (p.append (q.append (readCell (.inr (Timed150.j 0 3)))))⟩ := by
  let test := readCell (.inr (Timed150.j 0 3))
  have old : calibration gTwo (keys ∪ charge test) ≤ cap C gTwo := by
    dsimp only [test]
    rw [Finset.union_eq_left.mpr (Cells151.cost _)]
    exact fit D.1
  exact ⟨(pull u x D.1.1 p q a al bl test fits old).mpr D.2.2.2.1.2.1,
    fun h => D.2.2.2.2.1 ((pull v y D.2.1.1 p q d dr br test fits old).mp h)⟩

end Seeker.Raw280
