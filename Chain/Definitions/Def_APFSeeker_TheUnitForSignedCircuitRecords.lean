/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 140
name: APFSeeker_TheUnitForSignedCircuitRecords
title: Unit in the signed circuit records
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 140, Unit140.lean and its original source and build records.
statement: Defines unit data for signed circuit records, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_every_planar_pattern_has_a_closed_field_of_quarter_turn_links
import Theorems.Thm_APFOne_the_four_loop_tables_at_a_place_read_the_flux_beside_it_as_a_quarter_turn_so_they_see_the_unit_just_where_that_flux_is_odd_and_under_K_the_target_makes_every_count_odd

set_option autoImplicit false

namespace Seeker.Unit140

open APFOne APFOne.TubesInSpace APFOne.TheHandOfAPlace

open APFOne.SibsFluxClosure (LinksQ)

open APFPaper6.TurnRule3 (V3)

open APFPaper6.MarkGrid (behind)

open Seeker.Incidence139 Seeker.Patterns139

def stripe : LinksQ := links (fun x _ => if x % 2 = 0 then 1 else 0)

end Seeker.Unit140
