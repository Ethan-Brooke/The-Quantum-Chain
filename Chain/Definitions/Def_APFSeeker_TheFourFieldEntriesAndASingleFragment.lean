/-
APF Foundation Ledger — definition candidate, 2026-12-10.
name: APFSeeker_TheFourFieldEntriesAndASingleFragment
title: Four field entries and the coordinate restriction on one fragment
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The original Whole099 field encoding and Primitive105 fragment classification.
status: Scope statement on the supplied original world of trial 091.
statement: The coordinate map reads all four Gaussian entries. A retained coordinate may stay or drop to zero.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_SharedWordsFromSumReading508
import Definitions.Def_APFOne_TheOccupantWhereTheCoupledStepLives

set_option autoImplicit false
open APFOccupant.Sum508 APFPaper6 APFPaper6.TwoWays APFPaper6.TwoWaysGrid APFOne
namespace Seeker.Whole099
/-- The two pairs of real coordinates on each original way, in their native order. -/
def four99 (j : Joint2) : Vec 4 :=
  ![⟨j.1.r,j.1.x⟩,⟨j.1.y,j.1.z⟩,⟨j.2.r,j.2.x⟩,⟨j.2.y,j.2.z⟩]
end Seeker.Whole099
open Seeker.Whole099 (four99)
namespace Seeker.Primitive105
/-- Whether the original fragment is the coupled native step. -/
abbrev coupled : {g h : APFOne.Ctx} → Fr g h → Prop
  | _,_,.knockBoth _ => True
  | _,_,_ => False

/-- A zero or the original coordinate, as one Gaussian integer. -/
def drops (F G : JField) : Prop :=
  ∀ p q k, four99 (G p q) k = 0 ∨ four99 (G p q) k = four99 (F p q) k
end Seeker.Primitive105
