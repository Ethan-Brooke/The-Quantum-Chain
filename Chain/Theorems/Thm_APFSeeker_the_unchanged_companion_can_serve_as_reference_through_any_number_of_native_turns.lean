/-
APF Foundation Ledger — private research, Seeker 292
name: APFSeeker_the_unchanged_companion_can_serve_as_reference_through_any_number_of_native_turns
title: The unchanged companion can serve as reference through any number of native turns
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 221, 278 and 291, master e6e14ea4.
statement: The unchanged companion can serve as reference through any number of native turns. The original mark receiver and the supplied one-way model have different operations.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_third_phase_is_the_unique_reference_for_the_original_positive_offer

set_option autoImplicit false

namespace Seeker.Reference292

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

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem calibrate (h : served C hr b w s (0,0)) :
    served C hr b (prepare w) (prepared s) (0,3) ∧
    (prepared s).1 = s.1 ∧ context89 (prepared s).2 0 = context89 s.2 0 := by
  refine ⟨secondPaid (secondPaid (secondPaid h)),rfl,?_⟩
  unfold prepared
  rw [keepOther _ 0 1 (by decide),keepOther _ 0 1 (by decide),keepOther _ 0 1 (by decide)]

theorem fixed (h : served C hr b w s (0,3)) (n : ℕ) :
    served C hr b (walk w n) (travel s n) (⟨n % 4,Nat.mod_lt _ (by decide)⟩,3) ∧
    (travel s n).1 = s.1 ∧ context89 (travel s n).2 1 = context89 s.2 1 := by
  induction n with
  | zero => exact ⟨h,rfl,rfl⟩
  | succ n ih =>
    have plus : (⟨n.succ % 4,Nat.mod_lt _ (by decide)⟩ : Fin 4) =
        ⟨n % 4,Nat.mod_lt _ (by decide)⟩ + 1 := by
      apply Fin.ext
      simp only [Fin.val_add,Fin.val_one]
      omega
    rw [walk,travel,plus]
    refine ⟨firstPaid ih.1,ih.2.1,?_⟩
    rw [keepOther _ 1 0 (by decide),ih.2.2]

theorem laps (h : served C hr b w s (0,3)) (n m : ℕ) :
    served C hr b ((walk w n).append (laps101 m)) (room101 m (travel s n)) (⟨n % 4,Nat.mod_lt _ (by decide)⟩,3) ∧
    (room101 m (travel s n)).1 = (room101 m s).1 ∧
    context89 (room101 m (travel s n)).2 1 = context89 s.2 1 := by
  obtain ⟨t,x,y⟩ := fixed h n
  exact ⟨Way278.flyPaid t m,Way278.flightEq _ _ x m,y⟩

theorem cycle (h : served C hr b w s (0,3)) :
    Withdraw191.joined C hr b w (walk w 4) s (travel s 4) :=
  coincide h (fixed h 4).1 (fixed h 4).2.1.symm

theorem onFour (h : served C hr b w s (0,3)) (m : ℕ) (rec : Rc → Bool)
    (k : Fin 3) (p : WordFrom APFTwoG.MarkWorld.Fr k) :
    ¬ ∀ n : ℕ, n < 4 →
      (APFTwoG.MarkWorld.InClass k (rec,asOne (room101 m (travel s n))) p ↔
        allowed C b ((walk w n).append (laps101 m))) := by
  intro fits
  apply noSingleAtThree rec k p
  intro i
  have d := (laps h i.val m).1
  have e : (⟨i.val % 4,Nat.mod_lt _ (by decide)⟩ : Fin 4) = i :=
    Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [e] at d
  have matchAt := fits i.val i.isLt
  rw [numberOf d.2.2] at matchAt
  exact matchAt.trans (fixedRead d).1

end Seeker.Reference292
