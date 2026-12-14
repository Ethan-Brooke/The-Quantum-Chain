/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 137
name: APFSeeker_the_native_impulse_columns_after_twenty_four_ticks_at_the_two_port_sites
title: The two home impulses at the two selected port sites after twenty-four ticks per way
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 137. Paper 24 Supplement v1.5, lines 413–437; recruitment.py, lines 1598–1628; Seeker 134 single-way native impulse field.
statement: Both literal home columns have the specified four integer entries at each selected site after 24 native ticks.
-/
import Definitions.Def_APFSeeker_TheFlatNativeImpulseColumnsAndTheThreeFlightSites

set_option autoImplicit false
open APFPaper6 APFPaper6.TurnRule3 Seeker.Field134
namespace Seeker.Field137

theorem firstColumns :
    flight 24 (basis true) firstSite = ⟨36,0,0,-144⟩ ∧
    flight 24 (basis false) firstSite = ⟨0,-120,60,0⟩ := by
  constructor <;> cbv

theorem secondColumns :
    flight 24 (basis true) secondSite = ⟨-96,0,0,-12⟩ ∧
    flight 24 (basis false) secondSite = ⟨0,-44,-32,0⟩ := by
  constructor <;> cbv

end Seeker.Field137
