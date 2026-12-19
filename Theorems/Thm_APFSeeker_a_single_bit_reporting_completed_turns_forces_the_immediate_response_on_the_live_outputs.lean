/-
APF Foundation Ledger — private research, Seeker 288
name: APFSeeker_a_single_bit_reporting_completed_turns_forces_the_immediate_response_on_the_live_outputs
title: Silence at rest and reporting complete one and two turn histories uniquely fix the bit update
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 286 and 287 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: Silence at rest and reporting complete one and two turn histories uniquely fix the bit update. Supplied original world. No identification of an arbitrary admitted word with the occupant's required hold.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_EveryUpdateOffersTheSameThreeSourceReadingsToTheOtherRing

set_option autoImplicit false

namespace Seeker.Raw288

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
open Seeker.Orient283
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)
open Seeker.Response284 Seeker.Raw286 Seeker.Raw287

theorem quiet (f : Rule) (h : endpoints f) (p : Fin 4) (b : Bool) :
    readAt f (held p) b = b := by
  cases b
  · exact (h p).1
  · have e := (h (p+3)).2.2.1
    rw [(h (p+3)).2.1,show p+3+1 = p by fin_cases p <;> rfl] at e
    exact e

theorem allCycles (f : Rule) (h : endpoints f) (p : Fin 4) (b : Bool) :
    cycleRead f p b = true := by
  cases b
  · exact (h p).2.1
  · have e := (h (p+3)).2.2.2
    rw [(h (p+3)).2.1,show p+3+1 = p by fin_cases p <;> rfl] at e
    exact e

theorem collapseCycle (f : Rule) (h : endpoints f) (p : Fin 4) (b : Bool) :
    cycleRead f p b =
      (readAt f (sample p 0))^[if p = 0 then 3 else if p = 1 then 1 else 2] b := by
  fin_cases p
  · let g := readAt f (sample 0 0)
    change readAt f (held 1) (g (g (g b))) = _
    simp only [quiet f h]
    rfl
  · let g := readAt f (sample 1 0)
    change readAt f (held 2) (readAt f (held 2) (readAt f (held 2) (g b))) = _
    simp only [quiet f h]
    rfl
  · let g := readAt f (sample 2 0)
    change readAt f (held 3) (readAt f (held 3) (g (g b))) = _
    simp only [quiet f h]
    rfl
  · let g := readAt f (sample 3 0)
    change readAt f (held 0) (readAt f (held 0) (g (g b))) = _
    simp only [quiet f h]
    rfl

theorem constantPower (g : Bool → Bool) (n : ℕ) (h : ∀ b, g^[n] b = true) :
    ∀ b, g b = true := by
  have keep : g true = true := calc
    g true = g (g^[n] true) := congrArg g (h true).symm
    _ = g^[n] (g true) := (Function.iterate_succ_apply' g n true).symm.trans
      (Function.iterate_succ_apply g n true)
    _ = true := h (g true)
  intro b
  cases b
  · by_contra e
    have a : g false = false := Bool.eq_false_iff.mpr e
    exact Bool.false_ne_true ((Function.iterate_fixed a n).symm.trans (h false))
  · exact keep

theorem immediate (f : Rule) (h : endpoints f) (p : Fin 4) (b : Bool) :
    readAt f (sample p 0) b = true :=
  constantPower _ _ (fun x => (collapseCycle f h p x).symm.trans (allCycles f h p x)) b

theorem uniqueRule (f : Rule) : endpoints f ↔ f = detect := by
  constructor
  · intro h
    funext a x y b
    cases a <;> cases x <;> cases y
    · exact (immediate f h 3 b).trans (Bool.or_true b).symm
    · exact (quiet f h 2 b).trans (Bool.or_false b).symm
    · exact (quiet f h 0 b).trans (Bool.or_false b).symm
    · exact (immediate f h 1 b).trans (Bool.or_true b).symm
    · exact (quiet f h 3 b).trans (Bool.or_false b).symm
    · exact (immediate f h 2 b).trans (Bool.or_true b).symm
    · exact (immediate f h 0 b).trans (Bool.or_true b).symm
    · exact (quiet f h 1 b).trans (Bool.or_false b).symm
  · rintro rfl
    unfold endpoints
    decide +kernel

end Seeker.Raw288
