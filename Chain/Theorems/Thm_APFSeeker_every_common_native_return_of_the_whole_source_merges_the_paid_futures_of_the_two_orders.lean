/-
APF Foundation Ledger — private research, Seeker 279
name: APFSeeker_every_common_native_return_of_the_whole_source_merges_the_paid_futures_of_the_two_orders
title: A common continuation that brings the entire memory together merges all paid futures of the two orders
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 278 and the original joined world, wires, held pair and clock laps on master d43787a4.
statement: A common continuation that brings the entire memory together merges all paid futures of the two orders. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_OneWireForTheCommonStartAndReturnOfTheTwoOriginalRings
import Theorems.Thm_APFSeeker_both_order_experiments_separate_whole_continuations_on_identical_traveling_grids

set_option autoImplicit false

namespace Seeker.Source279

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
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

variable {C : NNReal} {hr : Respects C} {b : Bool} {u v : LocalWord} {x y : Room}

/-- Even before the return, every designated side is the same. The two full
    continuation profiles differ. -/
theorem before (D : Distinction C hr b u v x y) :
    (∀ d : Dist gTwo, d.val x = d.val y) ∧ x.2 ≠ y.2 ∧ residual C x ≠ residual C y := by
  have diff := Way278.receiver D
  refine ⟨?_,fun e => diff (congrArg (residual C) (Prod.ext D.2.2.1 e)),diff⟩
  rintro ⟨d,hd⟩
  change d x = d y
  rcases hd with ⟨k,rfl⟩ | ⟨i,rfl⟩
  · exact congrArg (TiedGrid.readSide gTwo.1 k) D.2.2.1
  · simp only [marksSide,sideAt,D.1.2.1,D.2.1.2.1,Bool.true_or]

theorem continued {g h : Ctx} (p : Word Fr gTwo g) (t : Word Fr g h)
    {s : St g} (e : Executes step p x s) :
    (∃ z, Executes step (p.append t) x z) ↔ ∃ z, Executes step t s z := by
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨r,a,c⟩ := (executes_append step _ _ _ _).mp hz
    have eq : s = r := (Pair083.reached83 p e).symm.trans (Pair083.reached83 p a)
    exact ⟨z,eq.symm ▸ c⟩
  · rintro ⟨z,hz⟩
    exact ⟨z,(executes_append step _ _ _ _).mpr ⟨s,e,hz⟩⟩

/-- Includes common words that change context and that spend further keys.
    Admission of the continuation itself is not smuggled into the premises. -/
theorem merged (D : Distinction C hr b u v x y) {g : Ctx} (p : Word Fr gTwo g)
    {r s : St g} (a : Executes step p x r) (c : Executes step p y s) (same : r.2 = s.2) :
    r = s ∧
    ∀ {h : Ctx} (t : Word Fr g h),
      (InClass C gTwo (launch b) ⟨_,u.append (p.append t)⟩ ↔
       InClass C gTwo (launch b) ⟨_,v.append (p.append t)⟩) ∧
      (InClass C gTwo (launch b) ⟨_,u.append (p.append t)⟩ ↔
       (∃ z, Executes step t r z) ∧ calibration gTwo (keys ∪ charge (p.append t)) ≤ cap C gTwo) := by
  have e : r = s := Prod.ext (Way278.common p D.2.2.1 a c) same
  subst s
  refine ⟨rfl,fun {_} t => ?_⟩
  rw [D.1.1.2.2.2.2.2 (p.append t),D.2.1.1.2.2.2.2.2 (p.append t),
    continued p t a,continued p t c]
  exact ⟨Iff.rfl,Iff.rfl⟩

/-- No common executed return can leave a decoder of the earlier paid
    distinction in that same state. A log kept elsewhere is outside this claim. -/
theorem noRecovery (D : Distinction C hr b u v x y) {g : Ctx} (p : Word Fr gTwo g)
    {r s : St g} (a : Executes step p x r) (c : Executes step p y s) (same : r.2 = s.2) :
    ¬ ∃ back : St g → Room, residual C (back r) = residual C x ∧
      residual C (back s) = residual C y := by
  rintro ⟨back,l,h⟩
  rw [(merged D p a c same).1] at l
  exact (Way278.receiver D) (l.symm.trans h)

end Seeker.Source279
