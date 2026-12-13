/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 134
name: APFSeeker_the_two_native_impulse_columns_at_the_three_four_lap_sites
title: The two original impulse columns at three sites after twelve native ticks
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 134. Native MarkGrid.tickField and its actual home delta inputs in the original integer grid.
statement: Computes both full impulse columns at each of the three specified sites by direct kernel evaluation of the twelve original ticks.
-/
import Definitions.Def_APFSeeker_TheFlatNativeImpulseColumnsAndTheThreeFlightSites
set_option autoImplicit false
open APFPaper6 APFPaper6.TurnRule3
namespace Seeker.Field134

theorem firstColumns :
    flight 12 (basis true) firstSite = ⟨4,0,0,-8⟩ ∧
    flight 12 (basis false) firstSite = ⟨0,0,12,0⟩ := by
  constructor <;> decide +kernel

theorem secondColumns :
    flight 12 (basis true) secondSite = ⟨-8,0,0,0⟩ ∧
    flight 12 (basis false) secondSite = ⟨0,-4,0,0⟩ := by
  constructor <;> decide +kernel

theorem thirdColumns :
    flight 12 (basis true) thirdSite = ⟨8,0,0,4⟩ ∧
    flight 12 (basis false) thirdSite = ⟨0,-4,8,0⟩ := by
  constructor <;> decide +kernel

end Seeker.Field134
