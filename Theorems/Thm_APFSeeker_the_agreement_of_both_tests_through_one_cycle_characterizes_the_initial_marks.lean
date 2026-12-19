/-
APF Foundation Ledger — private research, Seeker 293
name: APFSeeker_the_agreement_of_both_tests_through_one_cycle_characterizes_the_initial_marks
title: The agreement of both tests through one cycle characterizes the initial marks
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 194, 278, 291 and 292, master e6e14ea4.
statement: The agreement of both tests through one cycle characterizes the initial marks. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_every_positive_reference_check_is_an_original_admitted_read

set_option autoImplicit false

namespace Seeker.Home293

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (readCell)
open Seeker.Frame194 Seeker.Axes277
open Seeker.Domain089 (context89)
open APFMark.Inside (twoModulators Wire runWire)
open Seeker.Destination291
open APFTwoG (NumG)
open APFTwoG.MarkWorld (Rc relay SideOpen)
open Seeker.Orbit101 (laps101 room101)
open Seeker.Reference292

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem tour (h : served C hr b w s a) (n : ℕ) :
    served C hr b (walk w n) (travel s n) (a.1+⟨n % 4,Nat.mod_lt _ (by decide)⟩,a.2) ∧
    (travel s n).1 = s.1 ∧ context89 (travel s n).2 1 = context89 s.2 1 := by
  induction n with
  | zero =>
    rw [show (⟨0 % 4,Nat.mod_lt _ (by decide)⟩ : Fin 4) = 0 from rfl,add_zero]
    exact ⟨h,rfl,rfl⟩
  | succ n ih =>
    have plus : (⟨n.succ % 4,Nat.mod_lt _ (by decide)⟩ : Fin 4) =
        ⟨n % 4,Nat.mod_lt _ (by decide)⟩ + 1 := by
      apply Fin.ext
      simp only [Fin.val_add,Fin.val_one]
      omega
    rw [walk,travel,plus,← add_assoc]
    refine ⟨firstPaid ih.1,ih.2.1,?_⟩
    rw [keepOther _ 1 0 (by decide),ih.2.2]

theorem fitIff (h : served C hr b w s a) : fits C b w ↔ a.2 = 3 := by
  have pt (n : ℕ) := (tour h n).1
  constructor
  · intro agree
    apply (onlyThree _).mp
    intro i
    let j := i - a.1
    have q := pt j.val
    have e : (⟨j.val % 4,Nat.mod_lt _ (by decide)⟩ : Fin 4) = j :=
      Fin.ext (Nat.mod_eq_of_lt j.isLt)
    rw [e,show a.1 + j = i by unfold j; abel] at q
    exact (finalIff q).1.symm.trans ((agree _ j.isLt).trans (fixedRead q).1)
  · intro e n _
    have q := pt n
    rw [e] at q
    exact (aligned _ q).1

theorem fitHome (h : served C hr b w home a) :
    (fits C b w ↔ raw Pair083.named83) ∧
    (fits C b w ↔ ready C b (inspect w)) :=
  ⟨(fitIff h).trans (atHome h.2.2),(fitIff h).trans (observe h).1.symm⟩

end Seeker.Home293
