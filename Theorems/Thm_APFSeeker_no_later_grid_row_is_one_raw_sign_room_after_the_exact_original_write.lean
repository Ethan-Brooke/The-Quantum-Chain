/-
APF Foundation Ledger — private research, Seeker 200
name: APFSeeker_no_later_grid_row_is_one_raw_sign_room_after_the_exact_original_write
title: The exact original writer leaves a multiple of four that every subsequent typed word preserves
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 199 and 145, the original pair book, native clocks and word grammar, APFOne.OneParity.
statement: The exact original writer leaves a multiple of four that every subsequent typed word preserves. Original supplied receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheDiagonalVisitAndTheTwoServedHomesAroundOneMidpoint

set_option autoImplicit false

namespace Seeker.Clock200

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond)
open APFPaper6.MarkGrid (ahead behind)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (gainPair madePairF)

open APFOne.CornerScalar (field joint num state)
open APFPaper6.TwoWaysGrid (madeF madeFirstF madeSecondF)
open APFSib.Undoing (Raw)

/-- The local projection step follows the compact 097 scalar calculation. -/
theorem projectOne (n : ℤ × ℤ) (w s : Bool) (p : V3) (F : JField) :
    madeF w p s (field n F) = field n (madeF w p s F) := by
  funext a b
  cases w <;> cases s <;> by_cases h : a=p <;> by_cases e : b=p <;>
    simp [madeF,madeFirstF,madeSecondF,h,e,field,joint,num,TwoWays.cmul,TwoWays.gainFirst,TwoWays.gainSecond,
      MarkWorld.partOn,zeroJ]

theorem scaleAct (n : ℤ × ℤ) {g h : Ctx} (f : Fr g h) (x : St g) :
    act f (state n x) = state n (act f x) := by
  cases f with
  | marks => rfl
  | knockBoth => exact Prod.ext (Prod.ext rfl (CornerScalar.turn n _)) rfl
  | grid _ a =>
    cases a with
    | rd | rdPair => rfl
    | tick1 => exact Prod.ext (Prod.ext rfl (CornerScalar.tick n _ _).1) rfl
    | tick2 => exact Prod.ext (Prod.ext rfl (CornerScalar.tick n _ _).2) rfl
    | mk w p s => exact Prod.ext (Prod.ext rfl (projectOne n w s p _)) rfl
    | mkPair p s =>
      refine Prod.ext (Prod.ext rfl ?_) rfl
      change onlyAtJ p p (gainPair s (joint n _)) = field n (onlyAtJ p p _)
      rw [CornerScalar.project,CornerScalar.localized]

theorem keepsFactor (n : ℤ × ℤ) {g h : Ctx} (w : Word Fr g h) (x : St g)
    {z : St h} (e : Executes step w (state n x) z) :
    ∃ y : St h, z = state n y := by
  induction w with
  | nil => exact ⟨x,Eq.symm e⟩
  | cons f t ih =>
    obtain ⟨_,⟨_,rfl⟩,rest⟩ := e
    rw [scaleAct] at rest
    exact ih _ rest

theorem noSign (a : Num4) : ¬ Raw (num (0,-4) a) := by
  intro h
  have e := h.1
  simp only [num,TwoWays.cmul] at e
  omega

theorem noSingleRoom {g : Ctx} {w : Word Fr gTwo g} {z : St g}
    (e : Executes step w s0 z) (p q : V3) :
    ¬ Raw (z.1.2 p q).1 ∧ ¬ Raw (z.1.2 p q).2 := by
  let x := ServingMotion.finish (FirstPairRecord.target site named83)
  obtain ⟨y,eq⟩ := keepsFactor (0,-4) w x (z := z) e
  rw [eq]
  exact ⟨noSign (y.1.2 p q).1,noSign (y.1.2 p q).2⟩

end Seeker.Clock200
