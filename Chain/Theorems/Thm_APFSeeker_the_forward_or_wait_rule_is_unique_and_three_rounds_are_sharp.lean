/-
APF Foundation Ledger — private research, Seeker 293
name: APFSeeker_the_forward_or_wait_rule_is_unique_and_three_rounds_are_sharp
title: The forward or wait rule is unique and three rounds are sharp
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 194, 278, 291 and 292, master e6e14ea4.
statement: The forward or wait rule is unique and three rounds are sharp. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_three_identical_blocks_align_every_held_companion_and_hold_it_there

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

theorem rule (j : Fin 4) : chooseStep (fun x y => x || y) j = advance j := by
  revert j
  decide +kernel

theorem onlyRule (f : Bool → Bool → Bool) :
    (chooseStep f 3 = 3 ∧ ∀ j, ∃ n : ℕ, (chooseStep f)^[n] j = 3) ↔
      f = (fun x y => x || y) := by
  constructor
  · rintro ⟨base,reach⟩
    have must (j : Fin 4) (ne : j ≠ 3) : f (eight j 3) (eight j 7) = true := by
      by_contra h
      have stuck : chooseStep f j = j := if_neg h
      obtain ⟨n,e⟩ := reach j
      exact ne ((Function.iterate_fixed stuck n).symm.trans e)
    have stop : f false false = false := by
      change (if f false false = true then (3 : Fin 4) + 1 else 3) = 3 at base
      cases k : f false false
      · rfl
      · rw [k,if_pos rfl] at base
        exact False.elim ((by decide : (3 : Fin 4) + 1 ≠ 3) base)
    funext x y
    cases x <;> cases y
    · exact stop
    · exact must 2 (by decide)
    · exact must 0 (by decide)
    · exact must 1 (by decide)
  · rintro rfl
    rw [show chooseStep (fun x y => x || y) = advance from funext rule]
    exact ⟨rfl,fun j => ⟨3,locks j 0⟩⟩

theorem short (f g : Fin 4 → Fin 4)
    (hf : ∀ j, f j = j ∨ f j = j+1) (hg : ∀ j, g j = j ∨ g j = j+1) :
    f 0 ≠ 3 ∧ g (f 0) ≠ 3 := by
  have small : ∀ i k : Fin 4, (i = 0 ∨ i = 0+1) → (k = i ∨ k = i+1) →
      i ≠ 3 ∧ k ≠ 3 := by decide +kernel
  exact small _ _ (hf 0) (hg _)

theorem signsNeeded :
    (¬ ∃ g : Bool → Bool, ∀ x y : Bool, g x = (x || y)) ∧
    (¬ ∃ g : Bool → Bool, ∀ x y : Bool, g y = (x || y)) := by
  constructor
  · rintro ⟨g,h⟩
    exact Bool.false_ne_true ((h false false).symm.trans (h false true))
  · rintro ⟨g,h⟩
    exact Bool.false_ne_true ((h false false).symm.trans (h true false))

end Seeker.Home293
