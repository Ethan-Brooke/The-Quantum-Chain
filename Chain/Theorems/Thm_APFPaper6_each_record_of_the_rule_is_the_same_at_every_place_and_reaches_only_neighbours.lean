/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-21; not gated, not reviewed)
name: APFPaper6_each_record_of_the_rule_is_the_same_at_every_place_and_reaches_only_neighbours
title: Each record of the rule is the same at every place and reaches only neighbours; a rule made of rules that are the same at every place is the same at every place; so three records in a row are
inputs_revision: 2026-11-20.2 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's rulings of 2026-11-21 10:31 HST (this seat's record).
 Def_APFPaper6_TheSameAtEveryPlaceAndOnlyNeighbours (this pass); Def_APFPaper6_AWaysNumberWithPartsInAnyRing.
consumes_inputs: none.
standing: PROVED, for the rule of this seat's definition files, with parts in any commutative ring. Nothing
 here is derived from the declared inputs. These say the rule on file MEETS the two rulings. They do
 not say the rulings give the rule.
statement:
 (a_hop_goes_past_a_move_of_the_places) for each of the three axes, a hop back or on, and a move of the
 places, can be done in either order.
 (each_record_of_the_rule_is_the_same_at_every_place) for the records along the three axes.
 (each_record_of_the_rule_reaches_only_neighbours) for a record along any axis.
 (a_rule_made_of_two_that_are_the_same_at_every_place_is_the_same_at_every_place).
 (three_records_in_a_row_are_the_same_at_every_place) for the records x, y, z.
reading: the rule on file has no holds in it; the rulings are said of where nothing is held.
not_claimed: that a rule which adds, is the same at every place and reaches only neighbours is a step of
 pieces (owed; the queue's items 1 and 8); anything about places that hold.
-/
import Definitions.Def_APFPaper6_TheSameAtEveryPlaceAndOnlyNeighbours
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

namespace APFPaper6.TurnRuleK

open APFPaper6.TurnRule3

variable {K : Type*} [CommRing K]

theorem a_hop_goes_past_a_move_of_the_places (d x : V3) :
    hopBack 0 (movedBy d x) = movedBy d (hopBack 0 x)
      ∧ hopOn 0 (movedBy d x) = movedBy d (hopOn 0 x)
      ∧ hopBack 1 (movedBy d x) = movedBy d (hopBack 1 x)
      ∧ hopOn 1 (movedBy d x) = movedBy d (hopOn 1 x)
      ∧ hopBack 2 (movedBy d x) = movedBy d (hopBack 2 x)
      ∧ hopOn 2 (movedBy d x) = movedBy d (hopOn 2 x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext <;> simp only [hopBack, hopOn, movedBy] <;> ring

theorem each_record_of_the_rule_is_the_same_at_every_place :
    SameAtEveryPlace (recordK (K := K) 0) ∧ SameAtEveryPlace (recordK (K := K) 1)
      ∧ SameAtEveryPlace (recordK (K := K) 2) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (intro d Q x
     obtain ⟨h0b, h0o, h1b, h1o, h2b, h2o⟩ := a_hop_goes_past_a_move_of_the_places d x
     simp only [recordK, h0b, h0o, h1b, h1o, h2b, h2o])

theorem each_record_of_the_rule_reaches_only_neighbours (a : ℕ) :
    ReachesOnlyNeighbours (recordK (K := K) a) := by
  intro Q Q' x h
  simp only [recordK]
  rw [(h a).1, (h a).2]

omit [CommRing K] in
theorem a_rule_made_of_two_that_are_the_same_at_every_place_is_the_same_at_every_place
    (R R' : (V3 → NumK K) → V3 → NumK K) (h : SameAtEveryPlace R) (h' : SameAtEveryPlace R') :
    SameAtEveryPlace (fun Q => R' (R Q)) := by
  intro d Q x
  have e : R (fun y => Q (movedBy d y)) = fun y => R Q (movedBy d y) := funext (h d Q)
  show R' (R (fun y => Q (movedBy d y))) x = R' (R Q) (movedBy d x)
  rw [e]
  exact h' d (R Q) x

theorem three_records_in_a_row_are_the_same_at_every_place :
    SameAtEveryPlace (runK (K := K) [0, 1, 2]) := by
  obtain ⟨s0, s1, s2⟩ := each_record_of_the_rule_is_the_same_at_every_place (K := K)
  have h := a_rule_made_of_two_that_are_the_same_at_every_place_is_the_same_at_every_place
    (fun Q => recordK (K := K) 1 (recordK 0 Q)) (recordK 2)
    (a_rule_made_of_two_that_are_the_same_at_every_place_is_the_same_at_every_place
      (recordK (K := K) 0) (recordK 1) s0 s1) s2
  exact h

end APFPaper6.TurnRuleK
