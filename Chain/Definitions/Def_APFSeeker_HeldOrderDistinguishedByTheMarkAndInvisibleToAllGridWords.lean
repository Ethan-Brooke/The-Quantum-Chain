/-
APF Foundation Ledger — private research, Seeker 278
name: APFSeeker_HeldOrderDistinguishedByTheMarkAndInvisibleToAllGridWords
title: Two histories with a distinguishing mark test and the same admissions for all grid words
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 277 and the original joined world, held pair and clock laps on master d43787a4.
statement: Two histories with a distinguishing mark test and the same admissions for all grid words. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TwoOrderedHeadingsAndOneFixedReadOnTheServedPair

set_option autoImplicit false

namespace Seeker.Way278

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (residual readCell)
open Seeker.Frame194 Seeker.Axes277
open APFPaper6
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

/-- Complete evidence on both arms at a given aligned cut. -/
def Distinction (C : NNReal) (hr : Respects C) (b : Bool) (u v : LocalWord) (x y : Room) : Prop :=
    served C hr b u x (spin (jPhase (0,0))) ∧
    served C hr b v y (jPhase (spin (0,0))) ∧
    x.1 = y.1 ∧
    Complete C hr b (offer u) x ∧ ¬InClass C gTwo (launch b) ⟨gTwo,offer v⟩ ∧
    charge (offer v) = keys ∧
    (∀ {h : GCtx} (p : Word TiedGrid.Fr gTwo.1 h),
      let t := liftGrid gTwo.2 p
      InClass C gTwo (launch b) ⟨_,u.append t⟩ ↔ InClass C gTwo (launch b) ⟨_,v.append t⟩) ∧
    (∀ {g : Ctx} (p : Word Fr gTwo g) {x' y' : St g},
      Executes step p x x' → Executes step p y y' → x'.1 = y'.1)

end Seeker.Way278
