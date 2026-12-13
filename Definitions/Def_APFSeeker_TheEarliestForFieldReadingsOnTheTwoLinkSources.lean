/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 144
name: APFSeeker_TheEarliestForFieldReadingsOnTheTwoLinkSources
title: Earliest in the field readings on the two link sources
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 144, Earliest144.lean and its original source and build records.
statement: Original projected room, including the full joint field, whole book and literal mark memory. Link tables are separate components of the extended state.
-/
import Theorems.Thm_APFSeeker_the_upstream_statements_for_field_readings_on_the_two_link_sources
import Theorems.Thm_APFSeeker_the_cone_statements_for_link_geometry_and_receiver_execution

set_option autoImplicit false

namespace Seeker.Earliest144

open APFOne APFOne.Quarter APFPaper6.TurnRule3

open Seeker.Native142 (value next axis radius inside outside combine)

open Seeker.Trial142 (reached)

/-- Original projected room, including the full joint field, whole book and
literal mark memory. Link tables are separate components of the extended state. -/
noncomputable def room (n : Nat) (L : LinksQ) (k : Fin 2) :=
  let s := reached n (Trial143.serviceEnd L k)
  (s.1.1,s.2)

end Seeker.Earliest144
