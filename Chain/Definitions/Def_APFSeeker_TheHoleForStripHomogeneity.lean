/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 159
name: APFSeeker_TheHoleForStripHomogeneity
title: Hole in the strip homogeneity
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 159, Hole159.lean and its original source and build records.
statement: The removed xy square at each height is strictly above the observation ceiling.
-/
import Theorems.Thm_APFSeeker_the_trial_statements_for_perpendicular_strip_reading
import Theorems.Thm_APFSeeker_the_models_statements_for_link_geometry_and_receiver_execution

set_option autoImplicit false

namespace Seeker.Hole159

open APFOne APFOne.Quarter APFOne.TilingUnderH APFOne.TubesInSpace

open APFPaper6.TurnRule3 (V3)

open APFPaper1.Continuation Seeker.Incidence139 Seeker.Receiver148

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.TrialField140 (liftRoom)

open Seeker.Trial142 (served)

open Seeker.Patterns139 (links)

/-- The removed xy square at each height is strictly above the observation ceiling. -/
def row (R : ℕ) : ℤ := 2 * ((R : ℤ) + 2)

def pattern (R : ℕ) (x y : ℤ) : ZMod 4 :=
  if x = 0 ∧ y = row R then 0 else Geometry142.pattern false x y

end Seeker.Hole159
