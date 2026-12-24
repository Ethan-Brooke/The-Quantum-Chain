/-
name: APFBuilder_The_strict_step_for_a_mark_that_stays_drawn_is_a_case_of_the_rule_left_open_what_runs_by_it_runs_by_the_older_step_and_five_things_said_with_the_older_step_fail_by_it
title: The strict step for a mark that stays drawn is a case of the rule left open, what runs by it runs by the older step, and five things said with the older step fail by it
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, the strict step of record 271 beside the older one (Closet builder/674), 23 December 2026. Research, carried under record 196. What fails by it is Sib's of that day, said on the new name. Definitions are placed apart from theorems.
status: PROVED (standard axioms or fewer).
statement: in words.
 the_strict_step_is_one_of_them, the_same_steps, what_runs_strictly_runs, a_word_that_runs_strictly_runs, with_nothing_kept_they_are_one, the_common_knock_always_runs, the_pair_is_never_read_so, no_turning_back, before_and_not_after, three_and_so_the_fourth, no_hold_that_runs_changes_the_fourth, the_same_words, what_follows_does_not_tell_the_book.
note: The older step stays on the tree as it is, and this one stands beside it. The meaning is record 271. No count changes. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_TheStrictStepAHoldRunsOnlyIfItLeavesEachKeptOutputAsItWasWhateverTheRingsRead

set_option autoImplicit false

namespace APFBuilder.StrictStep

open APFPaper1.Continuation APFPaper1.Source APFB06 APFSib.MobiusOccupant.ContextHoldReach APFBuilder.K1OnHeldRings APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFSib.K1OnRecords APFSib.K1OnNRings APFBuilder.AnyRule

/-- **The strict step is a case of the rule left open,** so what is proved for any such rule holds by it: K2 to K5 and the closing theorem. -/
theorem the_strict_step_is_one_of_them (m : Made) : @stepAny strict m = stepS m := by
  funext g h f x y
  cases f <;> rfl

theorem the_same_steps : @stepAny strict = stepS := funext the_strict_step_is_one_of_them

/-- **What runs by the strict step runs by the older one,** from the same state to the same state. -/
theorem what_runs_strictly_runs (m : Made) {g h : ℕ} (f : Fr g h) (x : StM m g) (y : StM m h) (k : stepS m g h f x y) : stepM m g h f x y := by
  cases f with
  | hold h => obtain ⟨e, k⟩ := k; exact ⟨e, fun o ho => by rw [e]; simpa only [m.acts] using k o ho (m.outs _ x.1)⟩
  | draw o => exact k

theorem a_word_that_runs_strictly_runs (m : Made) {g h : ℕ} (w : Word Fr g h) : ∀ (x : StM m g) (y : StM m h),
    Executes (stepS m) w x y → Executes (stepM m) w x y := by
  induction w with
  | nil => exact fun _ _ k => k
  | cons f w ih => exact fun x y ⟨s, a, b⟩ => ⟨s, what_runs_strictly_runs m f x s a, ih s y b⟩

/-- **With nothing kept, the two steps are one.** -/
theorem with_nothing_kept_they_are_one (m : Made) {g h : ℕ} (f : Fr g h) (x : StM m g) (y : StM m h) (hx : x.2 = ∅) :
    stepS m g h f x y ↔ stepM m g h f x y := by
  refine ⟨what_runs_strictly_runs m f x y, fun k => ?_⟩
  cases f with
  | hold a => exact ⟨k.1, fun o ho => absurd (hx ▸ ho) (Finset.notMem_empty o)⟩
  | draw o => exact k

/-- **The common knock always runs,** whatever is kept. -/
theorem the_common_knock_always_runs (m : Made) {g : ℕ} (x : StM m g) :
    stepS m g g (Fr.hold (commonHold (g + 1))) x (m.act _ (commonHold (g + 1)) x.1, x.2) :=
  ⟨rfl, fun o _ q => by rw [the_common_hold_is_the_common_knock]; exact congrFun (read_against_one_more_ring_the_common_knock_changes_nothing q).1 o⟩

open APFAuditor.Register296 in
/-- Rows 4443 and 4455: the word that reads a pair of kept answers never runs, matching or not. -/
theorem the_pair_is_never_read_so (m : Made) (a b x y : Bool) (back : Hold 3) {g : ℕ} (tail : Word Fr 2 g) (z : StM m g) :
    ¬ Executes (stepS m) (readTwo a b back tail) (cut m x y) z := by
  rintro ⟨s, ⟨-, h⟩, -⟩
  have h1 := h (keyA x) (by simp [cut, marks]) (fun _ => false)
  have h2 := h (keyA x) (by simp [cut, marks]) (fun p => decide (p.1 = 1 ∧ p.2 = true))
  revert h1 h2
  cases a <;> cases b <;> cases x <;> decide

open Astra.DeliveredKnock Astra.DeliveredKnock.GuardExample in
/-- Row 4307: the word that draws and then turns back never runs, from any state. -/
theorem no_turning_back (x y : StM plain 1) : ¬ Executes (stepS plain) deliver x y := by
  rintro ⟨s, ⟨hs, -⟩, t, ⟨-, h⟩, -⟩
  exact absurd (h cell (by rw [hs]; exact Finset.mem_insert_self _ _))
    (by decide : ¬ ∀ q : Outs 2, readAgainst (Astra.DeliveredKnock.GuardExample.back.act q) cell = readAgainst q cell)

open Astra.DeliveredKnock Astra.DeliveredKnock.GuardExample in
/-- Row 4279: a word can run with the knock before it and without, and still the knock cannot be done after it. -/
theorem before_and_not_after : ∃ (S : Fin 2 → Bool) (x y a b : StM plain 1), valid plain x ∧
    Executes (stepS plain) (localStep S) x y ∧ Executes (stepS plain) (Word.single (Fr.draw cell)) x a ∧
    Executes (stepS plain) (Word.single (Fr.draw cell)) y b ∧
    ∀ z, ¬ Executes (stepS plain) (localStep (carried (Word.single (Fr.draw cell)) S)) a z := by
  obtain ⟨p, k1, k2⟩ : ∃ p : Outs 2, readAgainst p cell = true ∧ readAgainst ((knock dataRing).act p) cell = true := by decide
  refine ⟨dataRing, (p, ∅), ((knock dataRing).act p, ∅), (p, {cell}), ((knock dataRing).act p, {cell}), fun i hi => absurd hi (Finset.notMem_empty i),
    ⟨_, ⟨rfl, fun o ho => absurd ho (Finset.notMem_empty o)⟩, rfl⟩, ⟨_, ⟨rfl, k1⟩, rfl⟩, ⟨_, ⟨rfl, k2⟩, rfl⟩, ?_⟩
  rintro z ⟨s, ⟨-, h⟩, -⟩
  exact absurd (h cell (Finset.mem_singleton_self _))
    (by decide : ¬ ∀ q : Outs 2, readAgainst ((knock (carried (Word.single (Fr.draw cell) : Word Fr 1 1) dataRing)).act q) cell = readAgainst q cell)

/-- A hold of two rings and their reference that leaves those three alone at every reading leaves the fourth alone too. -/
theorem three_and_so_the_fourth : ∀ (σ : Equiv.Perm (Fin 3)) (u v : Fin 3 → Bool),
    (∀ o ∈ three, ∀ q : Outs 3, readAgainst ((⟨σ, u, v⟩ : Hold 3).act q) o = readAgainst q o) →
      ∀ o : Rd 2, ∀ q : Outs 3, readAgainst ((⟨σ, u, v⟩ : Hold 3).act q) o = readAgainst q o := by decide +kernel

/-- Row 5246: an output can have no record kept, and still no hold that runs changes it. -/
theorem no_hold_that_runs_changes_the_fourth (m : Made) (x : m.X 2) (h : Hold 3) (y : StM m 2) (k : stepS m 2 2 (Fr.hold h) (x, three) y) :
    ((0, true) : Rd 2) ∉ three ∧ ∀ o : Rd 2, readAgainst (m.outs _ y.1) o = readAgainst (m.outs _ x) o := by
  refine ⟨by decide, fun o => ?_⟩
  obtain ⟨rfl, k⟩ := k
  simpa only [m.acts] using three_and_so_the_fourth h.σ h.b h.c k o (m.outs _ x)

/-- The same rings, and each book has those three. The same words run from both. -/
theorem the_same_words (m : Made) {h : ℕ} (w : Word Fr 2 h) : ∀ (x y : StM m 2), x.1 = y.1 → three ⊆ x.2 → three ⊆ y.2 →
    (∃ z, Executes (stepS m) w x z) → ∃ z, Executes (stepS m) w y z := by
  suffices H : ∀ {g h : ℕ} (w : Word Fr g h) (e : g = 2) (x y : StM m 2), x.1 = y.1 → three ⊆ x.2 → three ⊆ y.2 →
      (∃ z, Executes (stepS m) w (e ▸ x) z) → ∃ z, Executes (stepS m) w (e ▸ y) z from fun x y => H w rfl x y
  intro g h w
  induction w with
  | nil => intro e x y _ _ _ _; exact ⟨_, rfl⟩
  | cons f w ih =>
    intro e x y r hx hy hz
    cases f with
    | hold a =>
      subst e
      obtain ⟨z, s, ⟨hs, k⟩, t⟩ := hz
      obtain ⟨z', t'⟩ := ih rfl (m.act _ a x.1, x.2) (m.act _ a y.1, y.2) (by rw [r]) hx hy ⟨z, by rw [hs] at t; exact t⟩
      exact ⟨z', _, ⟨rfl, fun o _ => three_and_so_the_fourth a.σ a.b a.c (fun o' ho' => k o' (hx ho')) o⟩, t'⟩
    | draw o =>
      subst e
      obtain ⟨z, s, ⟨hs, k⟩, t⟩ := hz
      obtain ⟨z', t'⟩ := ih rfl (x.1, insert o x.2) (y.1, insert o y.2) r (hx.trans (Finset.subset_insert _ _)) (hy.trans (Finset.subset_insert _ _)) ⟨z, by rw [hs] at t; exact t⟩
      exact ⟨z', _, ⟨rfl, by show readAgainst (m.outs _ y.1) o = true; rw [← r]; exact k⟩, t'⟩

/-- Rows 5247 and 5253: **what can follow does not always tell which records are kept.** On two rings, whatever they read, a book with three of the four
outputs and a book with all four have the same words after them, at the same bills. -/
theorem what_follows_does_not_tell_the_book (m : Made) (e : NNReal) (C : ℕ → NNReal) (x : m.X 2) :
    CtS m e C 2 (x, three) = CtS m e C 2 (x, Finset.univ) ∧ three ≠ Finset.univ :=
  ⟨funext fun w => propext (and_congr ⟨the_same_words m w.2 _ _ rfl (Finset.Subset.refl _) (Finset.subset_univ _), the_same_words m w.2 _ _ rfl (Finset.subset_univ _) (Finset.Subset.refl _)⟩ Iff.rfl), by decide⟩

end APFBuilder.StrictStep
