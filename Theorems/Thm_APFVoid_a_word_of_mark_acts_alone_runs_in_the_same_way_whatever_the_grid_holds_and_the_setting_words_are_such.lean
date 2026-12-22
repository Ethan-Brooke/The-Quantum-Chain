/-
name: APFVoid_a_word_of_mark_acts_alone_runs_in_the_same_way_whatever_the_grid_holds_and_the_setting_words_are_such
title: A word of mark acts alone runs in the same way whatever the grid holds, and the setting words are such
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Put any grid state in place of the one there: a word of mark acts alone runs as before and leaves that grid.
 2. The calibrated setting words have mark acts alone.
note: The 093 trial as supplied: its fields, its joint grammar and its original service. A calibrated instrument, and no input is replaced. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_WordsOfMarkActsAloneAndARoomWithItsGridReplaced
import Theorems.Thm_APFVoid_one_calibration_from_any_memory_shows_the_second_ring_and_two_crossings_put_the_signed_coefficient_on_the_lower_heading
import Definitions.Def_APFVoid_TheSecondRingsDisplayAndTheTwoCrossingsOfIt

set_option autoImplicit false

namespace Astra.DisplayReplay093

open APFPaper1.Continuation APFOne

theorem replay {g h : Ctx} (w : Word Fr g h) (x : St g) (y : St h) (J : APFPaper6.TiedGrid.St)
    (onlyMarks : marks w = true) (go : Executes step w x y) : Executes step w (grid J x) (grid J y) := by
  induction w with
  | nil => exact congrArg (grid J) go
  | cons f w ih =>
    obtain ⟨t,⟨on,rfl⟩,rest⟩ := go
    obtain ⟨first,tail⟩ := Bool.and_eq_true_iff.mp onlyMarks
    cases f with
    | marks => exact ⟨_,⟨on,rfl⟩,ih _ y tail rest⟩
    | grid | knockBoth => contradiction

theorem setting (n k : Fin 4) : marks (KeptSign093.settingWord n k) = true := by
  fin_cases n <;> fin_cases k <;> decide +kernel

end Astra.DisplayReplay093
