/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-21; not gated, not reviewed)
name: APFPaper6_ARuleThatLeavesRestUnturnedAndTheThirdCutOfTheCharter
title: What it is for a rule to leave a number that is the same at every place unturned; and the third cut of the charter of the step, in which the line on rest is ruled
inputs_revision: 2026-11-20.2 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's ruling of 2026-11-21 12:10 HST: "yes", to this seat's call "where nothing is held and
 the number is the same at every place, does a record leave it unturned?" (this seat's record,
 RULING_where_nothing_is_held_a_record_leaves_a_number_that_is_the_same_at_every_place_unturned_2026-11-21).
 His ruling of 2026-11-21 08:14 HST on corners. Def_APFPaper6_TheSecondCutOfTheCharter (pass 170), which
 this file does not change.
standing: SUPPLIED. Bare data. It meets no declared form. THIS SEAT'S READING, NOT RULED: "unturned" is
 typed as "given back times a plain number, the same plain number for every number". The plain number
 is there because this seat's records are written doubled. The third cut is this seat's; each line's
 name says where it stands.
statement: LeavesRestUnturned R: there is a plain number m such that R, run on the pattern with one number
 q at every place, gives m times q at every place, for every q. CharterThirdCut W has the lines of the
 second cut, but in place of "each record only doubles at rest" it has two: the ruling, that each
 record leaves rest unturned, and a supplied line that sets the scale, the plain number being two.
-/
import Definitions.Def_APFPaper6_TheSecondCutOfTheCharter
import Mathlib.Tactic.TypeStar

namespace APFPaper6.TurnRuleK

open APFPaper6.TurnRule3

variable {K : Type*} [CommRing K]

/-- At rest a rule gives the number back times a plain number: it does not turn it. -/
def LeavesRestUnturned (R : (V3 → NumK K) → V3 → NumK K) : Prop :=
  ∃ m : K, ∀ (q : NumK K) (x : V3), R (fun _ => q) x = scaleK m q

/-- The third cut of the charter of the step. Each line is named by its standing. -/
structure CharterThirdCut (W : RecordWorld K) : Prop where
  supplied_what_gives_nothing_when_doubled_is_nothing : ∀ t : K, t + t = 0 → t = 0
  published_each_record_can_be_undone :
    (∃ n : K, UndoneAlongOneAxis W.fwd1 W.bck1 n) ∧ (∃ n : K, UndoneAlongOneAxis W.fwd2 W.bck2 n)
      ∧ (∃ n : K, UndoneAlongOneAxis W.fwd3 W.bck3 n)
  ruled_2026_11_21_1210_at_rest_a_record_leaves_the_number_unturned :
    LeavesRestUnturned (oneAxisStep 0 W.fwd1 W.bck1)
      ∧ LeavesRestUnturned (oneAxisStep 1 W.fwd2 W.bck2)
      ∧ LeavesRestUnturned (oneAxisStep 2 W.fwd3 W.bck3)
  supplied_the_scale_of_each_record_is_two :
    (padd W.fwd1 W.bck1).near.r = 2 ∧ (padd W.fwd2 W.bck2).near.r = 2
      ∧ (padd W.fwd3 W.bck3).near.r = 2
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

end APFPaper6.TurnRuleK
