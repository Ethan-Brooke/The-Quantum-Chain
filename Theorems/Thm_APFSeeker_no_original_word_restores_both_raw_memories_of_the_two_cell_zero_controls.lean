/-
APF Foundation Ledger — theorem candidate, 2026-12-10.
name: APFSeeker_no_original_word_restores_both_raw_memories_of_the_two_cell_zero_controls
title: No original word restores both raw memories after their double knock
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: NoPeel106, original constructors and raw equality of complete mark memories.
status: Scope statement on the supplied original world of trial 091.
statement: The same word fails to undo both controls on any common supplied grid.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoKnockScopeAndTheOuterFormObserver
import Theorems.Thm_APFMark_two_modulators_in_one_context_each_places_part_runs_as_the_one_modulator_context_the_two_knocks_commute_and_the_carriers_records_see_only_the_difference_of_the_two_counts

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFOne APFOne.TurnWriter
open APFMark.Inside LawsOfForm
open Seeker.Dispatch (Room)
namespace Seeker.NoPeel106
theorem wire {d : Nat × Nat} (w : Wire d) {a b : APFMark.Listed.St d} (h : sameOuter a b) :
    sameOuter (runWire d w a) (runWire d w b) := by
  have expr (e : Expr) : outerBlank (drawCell d a e) = outerBlank (drawCell d b e) := by
    cases e with
    | blank | cross | beside => rfl
    | var k =>
      simp only [drawCell]
      split
      · exact h.1 _
      · split
        · exact h.2 _
        · rfl
  exact ⟨fun i => expr (w.1 i),fun j => expr (w.2 j)⟩

theorem fragment {g h : APFOne.Ctx} (f : Fr g h) (x y : St g) (p : sameOuter x.2 y.2) :
    sameOuter (act f x).2 (act f y).2 := by
  cases f with
  | grid => exact p
  | marks a f => cases f with
    | wire w => exact wire w p
    | read => exact p
  | knockBoth =>
    change sameOuter (knockFirst (knockSecond _)) (knockFirst (knockSecond _))
    simp only [← (APFMark.Wired.each_knock_is_one_wire_of_the_context_of_two _).1,
      ← (APFMark.Wired.each_knock_is_one_wire_of_the_context_of_two _).2]
    exact wire _ (wire _ p)

theorem word {g h : APFOne.Ctx} (w : Word Fr g h) {x y : St g} {z t : St h}
    (p : sameOuter x.2 y.2) (a : Executes step w x z) (b : Executes step w y t) :
    sameOuter z.2 t.2 := by
  induction w with
  | nil => cases a; cases b; exact p
  | cons f w ih =>
    obtain ⟨_,⟨_,rfl⟩,left⟩ := a
    obtain ⟨_,⟨_,rfl⟩,right⟩ := b
    exact ih (fragment f _ _ p) left right
private theorem firstOuter (g : TiedGrid.St) :
    sameOuter (act knock (sample g false)).2 (act knock (sample g true)).2 := by
  let a := (sample g false).2
  let b := (sample g true).2
  let feedback := runWire twoModulators.dims (feedBack twoModulators 0 0)
  let ring := runWire twoModulators.dims (firstRingWire firstCellIn)
  have atFeedback : sameOuter (feedback a) (feedback b) := by
    constructor
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;> rfl
  have loop (n : ℕ) : sameOuter (ring^[n] (feedback a)) (ring^[n] (feedback b)) := by
    induction n with
    | zero => exact atFeedback
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact wire _ ih
  have first : sameOuter (knockFirst a) (knockFirst b) := loop 4
  change sameOuter (knockFirst (knockSecond a)) (knockFirst (knockSecond b))
  rw [APFMark.Wired.the_two_knocks_can_be_taken_in_either_order a,
      APFMark.Wired.the_two_knocks_can_be_taken_in_either_order b,
      ← (APFMark.Wired.each_knock_is_one_wire_of_the_context_of_two (knockFirst a)).2,
      ← (APFMark.Wired.each_knock_is_one_wire_of_the_context_of_two (knockFirst b)).2]
  exact wire _ first

theorem collided (g : TiedGrid.St) :
    sameOuter (hit (sample g false)).2 (hit (sample g true)).2 ∧
    ¬ sameOuter (sample g false).2 (sample g true).2 := by
  refine ⟨fragment knock _ _ (firstOuter g),?_⟩
  intro h
  exact Bool.noConfusion (h.2 0)
/-- Already on two inputs with the identical arbitrary grid no common native
    word can restore both literal mark memories. No price restriction is needed. -/
theorem noCommon (g : TiedGrid.St) (w : Word Fr gTwo gTwo) :
    ¬ (restores w (sample g false) ∧ restores w (sample g true)) := by
  rintro ⟨⟨z,l,le⟩,⟨t,r,re⟩⟩
  have same := word w (collided g).1 l r
  rw [le,re] at same
  exact (collided g).2 same
end Seeker.NoPeel106
