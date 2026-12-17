/-
APF Foundation Ledger — private research, Seeker 206
name: APFSeeker_the_original_knock_executes_the_bare_joiner_on_the_two_outputs_and_forces_the_relative_chart_phase
title: The original common knock realizes imaginary exchange in exactly one relative output chart
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 194, Sib's E4 half turn and Builder pass 760 on the two hands.
statement: The original common knock realizes imaginary exchange in exactly one relative output chart. The physical application uses the supplied original receiver only. The matrix conditions are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoSimultaneousOutputColumnsOfTheHeldRingsAndTheirCommonKnock

set_option autoImplicit false

namespace Seeker.Mass206

open APFOne APFPaper1.Continuation APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Interface149 (eight)
open Seeker.Time185 Seeker.Frame194
open APFPaper6.TurnRule3 (Num4)
open APFSib.TwoModulators (halfTurnRenaming)
open APFOne.DiracWalk Matrix
open scoped ComplexConjugate

open APFSib.Undoing (frame)

theorem rawSigns (s : Room) :
    ((reading s).r : ℝ) ^ 2 = 1 ∧ ((reading s).x : ℝ) ^ 2 = 1 := by
  have r : ∀ t : Bool, (APFMark.Inside.signZ t : ℝ) ^ 2 = 1 := by
    intro t
    cases t <;> simp [APFMark.Inside.signZ]
  simp [reading,APFMark.Inside.numOfTwo,r]

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem bothRun (h : served C hr b w s a) :
    served C hr b (bothWord w) (both s) (a.1+1,a.2+1) ∧
    reading (both s) = frame (frame (reading s)) := by
  have z : served C hr b (bothWord w) (both s) (spin (spin a)) :=
    secondPaid (firstPaid h)
  exact ⟨z,by rw [readAt _ _ z.2.2,readAt _ _ h.2.2,spinLaw,spinLaw]⟩

theorem joiner (h : served C hr b w s a) :
    hands (both s) = (-Complex.I) • (betaM *ᵥ hands s) := by
  rw [hands,chart,(bothRun h).2,hands,chart,betaM,fromBlocks_mulVec]
  funext j
  rcases j with j|j <;> fin_cases j <;>
    simp [Function.comp_def,split,outputA,outputB,frame,Matrix.neg_mulVec,← mul_assoc]

theorem uniqueChart (h : served C hr b w s a) (p : ℂ) :
    chart p (both s) = (-Complex.I) • (betaM *ᵥ chart p s) ↔ p = Complex.I := by
  constructor
  · intro eq
    have e := congrFun eq (.inr 0)
    rw [chart,(bothRun h).2,chart,betaM,fromBlocks_mulVec] at e
    have nz : ((reading s).r : ℂ) ≠ 0 := by
      have u := (rawSigns s).1
      intro z
      have q : (reading s).r = 0 := by exact_mod_cast z
      rw [q] at u
      norm_num at u
    apply mul_right_cancel₀ nz
    simpa [Function.comp_def,split,outputA,outputB,frame,Matrix.neg_mulVec] using e
  · rintro rfl
    exact joiner h

end Seeker.Mass206
