/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 143
name: APFSeeker_TheReferenceForOrientedSquareReadings
title: Reference in the oriented square readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 143, Reference143.lean and its original source and build records.
statement: The local hypotheses. Counts anywhere outside the rectangle are unrestricted.
-/
import Theorems.Thm_APFSeeker_the_locality_statements_for_oriented_square_readings
import Theorems.Thm_APFSeeker_the_sign_pair_statements_for_oriented_square_readings

set_option autoImplicit false

namespace Seeker.Reference143

open APFOne APFOne.Quarter APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid APFPaper6.TwoWays

open APFOne.TicksBeforePair (site)

open Seeker.Native142 (slice)

open Seeker.Trial142 (reached served)

open Seeker.TrialField140 (liftRoom)

open Seeker.PlanarTrial142 (pick inlet Flux)

open Seeker.SignPair143 (detector)

open Seeker.SignProbe143 (value flightFieldFor)

/-- The two signed face counts, with all remaining sample counts zero. -/
def pattern (t r : Bool) (x y : ℤ) : ZMod 4 :=
  if x = 0 ∧ y = 2 then Square143.sign t
  else if x = 0 ∧ y = 4 then Square143.sign r else 0

/-- The local hypotheses. Counts anywhere outside the rectangle are unrestricted. -/
def Matches (A : Flux) (t r : Bool) : Prop :=
  ∀ x y : ℤ, -1 ≤ x → x ≤ 1 → 1 ≤ y → y ≤ 4 → A x y = pattern t r x y

def joint (t r : Bool) : Joint2 :=
  match t,r with
  | false,false => (Pickup142.zeroN,⟨-16,0,0,-16⟩)
  | true,false => (⟨0,16,-16,0⟩,Pickup142.zeroN)
  | false,true => (⟨0,-16,16,0⟩,Pickup142.zeroN)
  | true,true => (Pickup142.zeroN,⟨16,0,0,16⟩)

end Seeker.Reference143
