/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 158
name: APFSeeker_TheModeForFieldContributionsAndSourceChanges
title: Mode in the field contributions and source changes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 158, Mode158.lean and its original source and build records.
statement: Defines mode data for field contributions and source changes, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_clock_statements_for_field_contributions_and_source_changes
import Theorems.Thm_APFPaper6_two_ways_on_the_grid_makings_across_places_and_record_free_words_one_to_one

set_option autoImplicit false

open APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid

open APFOne.TicksBeforePair (site)

open Seeker.Signal152 (delivered)

open Seeker.TwoHomes145 (remote)

open Seeker.Field134 (oneLap laps)

namespace Seeker.Mode158

def empty : JField := fun _ _ => zeroJ

def update (side : Bool) (f : JField) : JField :=
  Field134.out (oneLap side (oneLap true f))

noncomputable def reached (n : Fin 4) (sender side : Bool) : JField :=
  (Clock158.arrival side (delivered n sender)).1.2

def supported (f : JField) (j : ℤ) : Prop :=
  ∀ p q, p.x % 2 ≠ j % 2 → f p q = zeroJ

end Seeker.Mode158
