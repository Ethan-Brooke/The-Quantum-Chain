/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-21; not gated, not reviewed)
name: APFPaper6_TheCharterOfTheStep
title: The charter of the step: the data of a world's step, what is asked of it with each line named by its standing (supplied or ruled, with the ruling's date), the world on file, and the published conditions as one record
inputs_revision: 2026-11-20.2 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-21 09:43 HST: "yes", to this seat's question "Shall I build the charter first, and
 then take the rank-one lemma inside it?". His ruling of 2026-11-21 08:14 HST (at a corner the quarter
 turn of what a way holds is about the third axis; this seat's record).
 Def_APFPaper6_APieceAndAStepOnTheEightCorners (pass 161).
standing: SUPPLIED. Bare data and named assumptions. It meets no declared form. A FIRST CUT: it covers the
 step of three records and the one ruling that bears on its units. It is not the charter of the whole
 grid world. The names of the fields say this seat's reading of each line's standing; they change
 nothing about what is ruled.
statement: halfOf u s is one plus (s true) or minus (s false) the side map that goes with the unit u.
 StepWorld K is the data: the units that go with the first, second and third axes, and a piece for each
 of the eight corners. Charter W asks four things of it: that what gives nothing when doubled is nothing
 (supplied); that the first and third units have square minus one (supplied); that one plus the third
 unit carries the first to the second and the second to minus the first (RULED, 2026-11-21 08:14 HST);
 and that the step is three records, one along each axis in turn (supplied). worldOnFile is the world of
 pass 161. MeetsThePublishedConditions W gathers the three conditions of pass 161 for the step of W.
-/
import Definitions.Def_APFPaper6_APieceAndAStepOnTheEightCorners
import Mathlib.Tactic.TypeStar

namespace APFPaper6.TurnRuleK

variable {K : Type*} [CommRing K]

/-- One plus (forward) or minus (back) the side map that goes with the unit `u`. -/
def halfOf (u : NumK K) (s : Bool) : PieceK K :=
  ⟨⟨1, 0, 0, 0⟩, match s with
    | true => negK u
    | false => u⟩

/-- The data of a world's step. -/
structure StepWorld (K : Type*) where
  first : NumK K
  second : NumK K
  third : NumK K
  step : Bool → Bool → Bool → PieceK K

/-- The charter of the step. Each line is named by its standing. -/
structure Charter (W : StepWorld K) : Prop where
  supplied_what_gives_nothing_when_doubled_is_nothing : ∀ t : K, t + t = 0 → t = 0
  supplied_the_units_are_turns : W.first * W.first = -1 ∧ W.third * W.third = -1
  ruled_2026_11_21_0814_a_corner_is_a_quarter_turn_about_the_third_axis :
    (1 + W.third) * W.first = W.second * (1 + W.third)
      ∧ (1 + W.third) * W.second = -(W.first * (1 + W.third))
  supplied_the_step_is_three_records_one_along_each_axis :
    ∀ s1 s2 s3, W.step s1 s2 s3
      = pmul (halfOf W.third s3) (pmul (halfOf W.second s2) (halfOf W.first s1))

/-- The world on file. -/
def worldOnFile : StepWorld K := ⟨unitK 0, unitK 1, unitK 2, ourPiece⟩

/-- The published conditions, as far as this seat has written them. -/
structure MeetsThePublishedConditions (W : StepWorld K) : Prop where
  can_be_undone : CanBeUndone W.step 64
  adds_to_one : AddsTo W.step 8
  kept_by_half_turns : KeptByHalfTurns W.step

end APFPaper6.TurnRuleK
