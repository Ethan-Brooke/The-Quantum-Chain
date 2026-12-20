/-
APF Foundation Ledger — private research, Seeker 279
name: APFSeeker_two_orders_return_to_one_literal_source_and_one_whole_future_on_the_original_B06_trial
title: Two distinct paid histories return to precisely the same source and whole future on the original trial
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 278 and the original joined world, wires, held pair and clock laps on master d43787a4.
statement: Two distinct paid histories return to precisely the same source and whole future on the original trial. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_same_source_can_be_restored_after_either_order_at_every_flight_length_with_the_whole_original_bill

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

open Seeker.Radius102 (sharp visible)

theorem fixed (s : Room) : source (source s) = source s := rfl

theorem baseGrid (s : Room) : (source s).1 = s.1 := rfl

theorem paidSame {C : NNReal} {hr : Respects C} {b : Bool} {u v : LocalWord} {z : Room}
    (l : served C hr b u z (0,0)) (r : served C hr b v z (0,0))
    {g : Ctx} (t : Word Fr gTwo g) :
    InClass C gTwo (launch b) ⟨_,u.append t⟩ ↔ InClass C gTwo (launch b) ⟨_,v.append t⟩ :=
  (l.1.2.2.2.2.2 t).trans (r.1.2.2.2.2.2 t).symm

/-- No initial copy of the off-list forms is retained. The same native wire
    sets up the source and restores it. Stopping before the return retains the
    paid distinction. Both complete returns match the flight with no orders. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    HeldGrid138.OriginalRun C hr b 0 ∧
    let s := source home
    let w := (startLeg 0 0).append resetWord
    served C hr b w s (0,0) ∧ s.1 = home.1 ∧
    ∀ n : ℕ,
      let z := room101 n s
      let x := leftEnd s n
      let y := rightEnd s n
      let u := leftWord w n
      let v := rightWord w n
      Distinction C hr b u v x y ∧
      (∀ d : Dist gTwo, d.val x = d.val y) ∧ residual C x ≠ residual C y ∧
      z.2 = s.2 ∧ sharp z.1.2 (3*(n:ℤ)) ∧ (0 < n → visible z.1.2 (3*(n:ℤ))) ∧
      served C hr b (w.append (laps101 n)) z (0,0) ∧
      served C hr b (u.append resetWord) z (0,0) ∧
      served C hr b (v.append resetWord) z (0,0) ∧
      ∀ {g : Ctx} (t : Word Fr gTwo g),
        InClass C gTwo (launch b) ⟨_,(u.append resetWord).append t⟩ ↔
        InClass C gTwo (launch b) ⟨_,(v.append resetWord).append t⟩ := by
  obtain ⟨_,base⟩ := originalPair C hc hr
  obtain ⟨first,h⟩ := base b
  have paid := resetPaid h
  refine ⟨first,paid,baseGrid home,?_⟩
  intro n
  obtain ⟨d,plain,l,r⟩ := alternatives paid (fixed home) n
  have f := Way278.front first (baseGrid home) n
  exact ⟨d,(before d).1,(before d).2.2,rfl,f.1,f.2,plain,l,r,fun {_} t => paidSame l r t⟩

end Seeker.Source279
