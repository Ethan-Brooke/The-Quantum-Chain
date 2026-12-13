/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 139
name: APFSeeker_the_back_round_on_ordered_clock_moments_reverses_the_second_coefficient
title: In the fixed order of the two actual clock moments the reverse round gives the opposed drawing
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 139 at 87a9ab9d8ee7f31488adacdef21f203220aca9e7; original declarations in StripMoment139; Builder pass 608, section 3.
statement: In the fixed order of the two actual clock moments the reverse round gives the opposed drawing.
-/
import Definitions.Def_APFSeeker_OrderedCoefficientsOfTwoClockMoments
import Theorems.Thm_APFSeeker_a_signed_second_clock_moment_cannot_be_written_by_a_word_of_raw_carries

set_option autoImplicit false

namespace Seeker.StripMoment139

open APFOriented APFPaper5.K2.RunOfKnocks APFPaper5.K2.Record145
open APFOccupant.StripForm Seeker.Anchor139

/-- At arbitrary coefficients the second-moment sign is the conjugate of
Builder's first-side crossing by exchange of the two named slots. -/
theorem signInOrder (x : Bool × Bool) (c : Drawing (Bool × Bool)) :
    coefficients x (signSecond x c) =
      reenter (crossOne (reenter (coefficients x c))) := by
  have h : x ≠ knock (knock x) := by
    rcases x with ⟨a,b⟩
    cases a <;> cases b <;> decide
  simp [coefficients, signSecond, h, reenter, crossOne]

/-- In this order the reverse round produces the opposed clock, and the
forward round produces its literal negative. These are full drawing equalities. -/
theorem stripOnRest (x : Bool × Bool) :
    drawPair x (roundBack (coefficients x (restMoments x))) = opposedRest x ∧
    drawPair x (round (coefficients x (restMoments x))) = -(opposedRest x) := by
  constructor <;> funext y <;> rcases x with ⟨a,b⟩ <;> rcases y with ⟨c,d⟩ <;>
    cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- A reverse strip round agrees on this hold with changing only the second
moment's orientation; the bracket still requires a signed operation. -/
theorem backwardIsSignSecond (x : Bool × Bool) :
    drawPair x (roundBack (coefficients x (restMoments x))) =
      signSecond x (restMoments x) :=
  (stripOnRest x).1.trans (signedMoment x).symm

end Seeker.StripMoment139
