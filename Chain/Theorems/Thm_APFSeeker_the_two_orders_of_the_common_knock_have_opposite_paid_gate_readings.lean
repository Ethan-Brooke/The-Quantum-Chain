/-
APF Foundation Ledger — private research, Seeker 283
name: APFSeeker_the_two_orders_of_the_common_knock_have_opposite_paid_gate_readings
title: The orientation of a relative return is measured by one old gate on the two orders
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 193, 281 and 282 and the original joined world, wires, held pair and clock laps on master 92c707b6.
statement: The orientation of a relative return is measured by one old gate on the two orders. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_an_interrupted_return_reverses_the_phase_order_with_the_output_positions_fixed

set_option autoImplicit false

namespace Seeker.Orient283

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
open Seeker.Setting282 (common)
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}


theorem orders (h : served C hr b w s a) (v : List Bool) (rev : Bool) (d : Fin 4)
    (law : ∀ p, play v (held p) = held (motion rev d p)) :
    let u := (w.append both).append (program v)
    let z := (w.append (program v)).append both
    let x := finish v (next s)
    let y := next (finish v s)
    let i := InClass C gTwo (launch b) ⟨gTwo,offer u⟩
    let j := InClass C gTwo (launch b) ⟨gTwo,offer z⟩
    served C hr b u x (motion rev d (a.1+1),a.2+1) ∧
    served C hr b z y (motion rev d a.1+1,a.2+1) ∧ x.1 = y.1 ∧
    (joined C hr b u z x y ↔ rev = false) ∧
    (residual C x = residual C y ↔ rev = false) ∧
    ((i ↔ j) ↔ rev = false) ∧
    (i → Complete C hr b (offer u) x) ∧ (j → Complete C hr b (offer z) y) ∧
    charge (offer u) = keys ∧ charge (offer z) = keys := by
  have l := paid (commonPaid h) v (law (a.1+1))
  have r := commonPaid (paid h v (law a.1))
  have g : (finish v (next s)).1 = (next (finish v s)).1 :=
    (many v (next s) ((commonPaid h).2.1 0)).2.2.1.trans (many v s (h.2.1 0)).2.2.1.symm
  obtain ⟨eq,bit⟩ := orientation rev d a.1
  have back : residual C (finish v (next s)) = residual C (next (finish v s)) →
      rev = false := fun e => eq.mp (congrArg Prod.fst (Frame194.recover l r e))
  have forth : rev = false → joined C hr b ((w.append both).append (program v))
      ((w.append (program v)).append both) (finish v (next s)) (next (finish v s)) := by
    intro k
    rw [eq.mpr k] at l
    exact Own281.samePhase l r g
  obtain ⟨lp,lo,lf⟩ := fixedRead l
  obtain ⟨rp,ro,rf⟩ := fixedRead r
  refine ⟨l,r,g,⟨fun t => back t.2.2.2.1,forth⟩,⟨back,fun e => (forth e).2.2.2.1⟩,?_,
    fun i => lo (lp.mp i),fun i => ro (rp.mp i),lf,rf⟩
  rw [lp,rp]
  have booleans : ∀ p q : Bool, ((p = true ↔ q = true) ↔ p = q) := by decide
  exact (booleans _ _).trans bit

end Seeker.Orient283
