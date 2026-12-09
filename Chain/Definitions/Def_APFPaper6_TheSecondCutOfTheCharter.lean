/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-21; not gated, not reviewed)
name: APFPaper6_TheSecondCutOfTheCharter
title: The second cut of the charter of the step: a world given by the two pieces of each of its three records, with each line named by its standing
inputs_revision: 2026-11-20.2 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-21 11:17 HST, "yes - lets keep pushing here and get as far as we can in
 one go..." (a direction; no ruling). His ruling of 2026-11-21 08:14 HST that at a corner the quarter
 turn of what a way holds is about the third axis (this seat's record). The published eq. 17 as written
 for one line in pass 168. Def_APFPaper6_TheCharterOfTheStep (pass 162), which this file does not
 change; Def_APFPaper6_APieceAsAMemberOfARingAndAStepAlongOneAxis (pass 168).
standing: SUPPLIED. Bare data. It meets no declared form. The second cut is this seat's. Each line's name
 says where it stands: supplied (put in by this seat), published (the published condition, typed),
 condition (a condition this seat has no ruling for), ruled (the author's ruling, with its time). The
 line that a record only doubles at rest fixes the scale of the pieces at the one this seat's records
 are written in.
statement: pick P M s is P when s is true and M when it is false. A RecordWorld has, for each of three
 records, the piece that carries a number forward and the piece that carries it back, and a step on
 the eight corners. sideUnit P is minus the far side of P. asStepWorld reads a RecordWorld as a
 StepWorld whose three units are the side units of its three forward pieces. CharterSecondCut W has
 six lines: what gives nothing when doubled is nothing; each record meets the published condition for
 being undone; each record only doubles at rest; each record splits; the ruling on corners, said of
 the three side units; and the step is the three records in a row. recordWorldOnFile is the rule on
 file. ReachesOnlyAlong a R: what the rule R gives at a place depends only on the numbers one hop back
 and one hop on along the axis a.
-/
import Definitions.Def_APFPaper6_TheCharterOfTheStep
import Definitions.Def_APFPaper6_APieceAsAMemberOfARingAndAStepAlongOneAxis
import Mathlib.Tactic.TypeStar

namespace APFPaper6.TurnRuleK

open APFPaper6.TurnRule3

variable {K : Type*} [CommRing K]

/-- The forward piece when `s` is true, the piece back when it is false. -/
def pick (P M : PieceK K) (s : Bool) : PieceK K :=
  match s with
  | true => P
  | false => M

/-- A world given by the two pieces of each of its three records, and its step. -/
structure RecordWorld (K : Type*) where
  fwd1 : PieceK K
  bck1 : PieceK K
  fwd2 : PieceK K
  bck2 : PieceK K
  fwd3 : PieceK K
  bck3 : PieceK K
  step : Bool → Bool → Bool → PieceK K

/-- The unit of a record's side: minus the far side of its forward piece. -/
def sideUnit (P : PieceK K) : NumK K := negK P.far

/-- A world of records read as a world with three units and a step. -/
def asStepWorld (W : RecordWorld K) : StepWorld K :=
  ⟨sideUnit W.fwd1, sideUnit W.fwd2, sideUnit W.fwd3, W.step⟩

/-- The second cut of the charter of the step. Each line is named by its standing. -/
structure CharterSecondCut (W : RecordWorld K) : Prop where
  supplied_what_gives_nothing_when_doubled_is_nothing : ∀ t : K, t + t = 0 → t = 0
  published_each_record_can_be_undone :
    (∃ n : K, UndoneAlongOneAxis W.fwd1 W.bck1 n) ∧ (∃ n : K, UndoneAlongOneAxis W.fwd2 W.bck2 n)
      ∧ (∃ n : K, UndoneAlongOneAxis W.fwd3 W.bck3 n)
  condition_each_record_only_doubles_at_rest :
    padd W.fwd1 W.bck1 = pscal 2 ∧ padd W.fwd2 W.bck2 = pscal 2 ∧ padd W.fwd3 W.bck3 = pscal 2
  supplied_each_record_splits :
    (pminus (pmul (padj W.fwd1) W.fwd1) (pmul (padj W.bck1) W.bck1)).near = ⟨0, 0, 0, 0⟩
      ∧ (pminus (pmul (padj W.fwd2) W.fwd2) (pmul (padj W.bck2) W.bck2)).near = ⟨0, 0, 0, 0⟩
      ∧ (pminus (pmul (padj W.fwd3) W.fwd3) (pmul (padj W.bck3) W.bck3)).near = ⟨0, 0, 0, 0⟩
  ruled_2026_11_21_0814_a_corner_is_a_quarter_turn_about_the_third_axis :
    (1 + sideUnit W.fwd3) * sideUnit W.fwd1 = sideUnit W.fwd2 * (1 + sideUnit W.fwd3)
      ∧ (1 + sideUnit W.fwd3) * sideUnit W.fwd2
        = -(sideUnit W.fwd1 * (1 + sideUnit W.fwd3))
  supplied_the_step_is_the_three_records_in_a_row :
    ∀ s1 s2 s3, W.step s1 s2 s3
      = pmul (pick W.fwd3 W.bck3 s3) (pmul (pick W.fwd2 W.bck2 s2) (pick W.fwd1 W.bck1 s1))

/-- The rule on file as a world of records. -/
def recordWorldOnFile : RecordWorld K :=
  ⟨halfPiece 0 true, halfPiece 0 false, halfPiece 1 true, halfPiece 1 false, halfPiece 2 true,
    halfPiece 2 false, ourPiece⟩

/-- What the rule gives at a place depends only on the two numbers one hop away along the axis `a`. -/
def ReachesOnlyAlong (a : ℕ) (R : (V3 → NumK K) → V3 → NumK K) : Prop :=
  ∀ (Q Q' : V3 → NumK K) (x : V3),
    Q (hopBack a x) = Q' (hopBack a x) → Q (hopOn a x) = Q' (hopOn a x) → R Q x = R Q' x

end APFPaper6.TurnRuleK
