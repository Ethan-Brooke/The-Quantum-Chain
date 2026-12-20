/-
APF Foundation Ledger — private research, Seeker 282
name: APFSeeker_one_fixed_low_setting_on_both_original_orders_settles_the_pair_and_unites_every_paid_future
title: One common side setting erases the paid distinction while both raw feedback forms remain different
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 281, Sib OwnSteps and the original joined world, wires, held pair and clock laps on master 92c707b6.
statement: One common side setting erases the paid distinction while both raw feedback forms remain different. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_fixed_side_operation_on_every_reached_phase_pair_keeps_the_original_service_and_bill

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

variable {C : NNReal} {hr : Respects C} {b : Bool} {u v : LocalWord} {x y : Room}

theorem raw (s : Room) :
    (endRoom low s).2.2 0 = .cross (.beside (s.2.1 0) (.cross (s.2.2 0))) ∧
    (endRoom low s).2.2 9 = .cross (.beside (s.2.1 1) (.cross (s.2.2 9))) :=
  ⟨rfl,rfl⟩

theorem different (d : Distinction C hr b u v x y) :
    (endRoom low x).2.2 0 ≠ (endRoom low y).2.2 0 ∧
    (endRoom low x).2.2 9 ≠ (endRoom low y).2.2 9 := by
  constructor
  · intro e
    rw [(raw x).1,(raw y).1,Form.cross.injEq,Form.beside.injEq,Form.cross.injEq] at e
    exact (Raw280.feedback d).1 e.2
  · intro e
    rw [(raw x).2,(raw y).2,Form.cross.injEq,Form.beside.injEq,Form.cross.injEq] at e
    exact (Raw280.feedback d).2 e.2

theorem merge (d : Distinction C hr b u v x y) :
    let l := u.append (word low)
    let r := v.append (word low)
    let p := endRoom low x
    let q := endRoom low y
    served C hr b l p (0,0) ∧ served C hr b r q (0,0) ∧
    joined C hr b l r p q ∧ Complete C hr b (offer l) p ∧ Complete C hr b (offer r) q := by
  have a : served C hr b (u.append (word low)) (endRoom low x) (0,0) := paid d.1 low
  have c : served C hr b (v.append (word low)) (endRoom low y) (0,0) := paid d.2.1 low
  have e := (execute low x).2.2.1.trans (d.2.2.1.trans (execute low y).2.2.1.symm)
  exact ⟨a,c,Raw280.equalAtZero a c e,Raw280.answered a,Raw280.answered c⟩

theorem outside (d : Distinction C hr b u v x y) (t : List Own281.Move) :
    ¬ (residual C (Own281.run t x) = residual C (endRoom low x) ∧
       residual C (Own281.run t y) = residual C (endRoom low y)) := by
  rintro ⟨a,c⟩
  have eq := (merge d).2.2.1.2.2.2.1
  exact Own281.preserved d t (a.trans (eq.trans c.symm))

theorem noReverse (d : Distinction C hr b u v x y) (q : LocalWord) :
    ¬IsAdmittedReverse (Record := Rec) (Raw := St) (InClass C)
      (fun g w k => k ∈ resource g w) step (word low) q :=
  Own281.noRaw d (merge d).1 _ q (Or.inl (execute low x).1)

end Seeker.Setting282
