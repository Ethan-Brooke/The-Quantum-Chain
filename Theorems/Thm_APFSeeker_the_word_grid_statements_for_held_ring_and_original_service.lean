/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 138
name: APFSeeker_the_word_grid_statements_for_held_ring_and_original_service
title: Word grid in the held ring and original service
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 138, WordGrid138.lean and its original source and build records.
statement: Marks can affect whether a word executes. On two executions of that same word, identical starting grid/book components give identical ending grid/book components, however the marks differ.
-/
import Definitions.Def_APFOne_TheGridWorldWithTheTieAndTheWorldOfMarksInWordFormJoinedAsOneWorld

set_option autoImplicit false

open APFPaper1.Continuation APFOne

namespace Seeker.WordGrid138

/-- The grid and its record book after a native fragment depend only on the starting grid and book. -/
theorem fragment {g h : Ctx} (f : Fr g h) {x y : St g} (grid : x.1 = y.1) :
    (act f x).1 = (act f y).1 := by
  rcases x with ⟨gx, mx⟩
  rcases y with ⟨gy, my⟩
  change gx = gy at grid
  subst gy
  cases f <;> rfl

/-- Marks can affect whether a word executes. On two executions of that same word, identical
starting grid/book components give identical ending grid/book components, however the marks differ. -/
theorem sameGrid {g h : Ctx} (w : Word Fr g h)
    {x y : St g} {z v : St h} (grid : x.1 = y.1)
    (first : Executes step w x z) (second : Executes step w y v) : z.1 = v.1 := by
  induction w with
  | nil =>
    subst z
    subst v
    exact grid
  | cons f rest ih =>
    obtain ⟨_, ⟨_, rfl⟩, tailX⟩ := first
    obtain ⟨_, ⟨_, rfl⟩, tailY⟩ := second
    exact ih (fragment f grid) tailX tailY

end Seeker.WordGrid138
