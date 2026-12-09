/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-21; not gated, not reviewed)
name: APFPaper6_TheSameAtEveryPlaceAndOnlyNeighbours
title: Two rulings written as statements about a rule on numbers at every place: the rule is the same at every place, and what it gives at a place depends only on the numbers at the neighbouring places
inputs_revision: 2026-11-20.2 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's rulings of 2026-11-21 10:31 HST: "a - yes, B yes, C, lets figure it out when the time is
 right", to this seat's calls A ("Where nothing is held, is the rule the same at every place?") and B
 ("In one record, does a way reach only a neighbouring place?") (this seat's record,
 RULING_where_nothing_is_held_the_rule_is_the_same_at_every_place_and_in_one_record_a_way_reaches_only_a_neighbouring_place_2026-11-21).
 Def_APFPaper6_AWaysNumberWithPartsInAnyRing (pass 159).
standing: SUPPLIED. Bare data. It meets no declared form. The two statements are this seat's writing of the
 two rulings for a rule that takes a number at every place to a number at every place. The second is
 read to the letter: what the rule gives at a place depends on the numbers at the six neighbouring
 places and on nothing else, the place's own number included. If the author means that a way may also
 stay where it is, the second is to be widened.
statement: movedBy d x is the place x moved by d. SameAtEveryPlace R: moving every number by d and then
 running R is running R and then moving by d. ReachesOnlyNeighbours R: two patterns of numbers that
 agree at the six neighbours of a place are given the same number at that place by R.
-/
import Definitions.Def_APFPaper6_AWaysNumberWithPartsInAnyRing
import Mathlib.Tactic.TypeStar

namespace APFPaper6.TurnRuleK

open APFPaper6.TurnRule3

variable {K : Type*} [CommRing K]

/-- The place `x` moved by `d`. -/
def movedBy (d x : V3) : V3 := ⟨x.x + d.x, x.y + d.y, x.z + d.z⟩

/-- The rule is the same at every place. -/
def SameAtEveryPlace (R : (V3 → NumK K) → V3 → NumK K) : Prop :=
  ∀ (d : V3) (Q : V3 → NumK K) (x : V3), R (fun y => Q (movedBy d y)) x = R Q (movedBy d x)

/-- What the rule gives at a place depends only on the numbers at the six neighbouring places. -/
def ReachesOnlyNeighbours (R : (V3 → NumK K) → V3 → NumK K) : Prop :=
  ∀ (Q Q' : V3 → NumK K) (x : V3),
    (∀ a : ℕ, Q (hopBack a x) = Q' (hopBack a x) ∧ Q (hopOn a x) = Q' (hopOn a x)) →
      R Q x = R Q' x

end APFPaper6.TurnRuleK
