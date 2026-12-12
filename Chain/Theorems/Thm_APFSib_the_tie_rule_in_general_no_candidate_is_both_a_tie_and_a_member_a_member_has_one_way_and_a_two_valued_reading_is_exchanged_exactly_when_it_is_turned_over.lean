/-
APF Foundation Ledger — theorem node (Sib, 2026-12-02; master header 2026-12-10; not gated, not reviewed)
name: APFSib_the_tie_rule_in_general_no_candidate_is_both_a_tie_and_a_member_a_member_has_one_way_and_a_two_valued_reading_is_exchanged_exactly_when_it_is_turned_over
title: The tie rule in general: no candidate is both a tie and a member, a member has one way, and a two-valued reading is exchanged exactly when it is turned over
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-02 22:14 Pacific, call B as advised.
status: PROVED (standard axioms). Of any states, ways, turns and candidate.
statement: (1) No candidate is both a tie and a member of a way. (2) A candidate that is a member of two ways has
 them the same. (3) A two-valued reading is exchanged by a map exactly when the map turns it over.
note: Not here: that every candidate is a tie or a member, a fact of a world, not of the rule. Nothing is said
 of a price.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheTieRuleInGeneralACandidateWithTwoSidesIsATieWhenTurnsOfTwoWaysExchangeItsSidesAndAMemberOfAWayWhenOnlyThatWaysTurnsDo

set_option autoImplicit false

namespace APFSib.TieRuleGeneralThm

open APFSib.TieRuleGeneral

universe u v

variable {X : Type u} {W : Type v}

/-- 1. No candidate is both a tie and a member of a way. -/
theorem no_candidate_is_both_a_tie_and_a_member (turns : W → Set (X → X)) (w : W)
    (side : Bool → X → Prop) : ¬ (IsTie turns side ∧ IsMemberOf turns w side) := by
  rintro ⟨⟨a, b, hab, ha, hb⟩, -, honly⟩
  by_cases h : a = w
  · exact honly b (fun hbw => hab (h.trans hbw.symm)) hb
  · exact honly a h ha

/-- 2. A member has one way. -/
theorem a_member_has_one_way (turns : W → Set (X → X)) (w w' : W) (side : Bool → X → Prop)
    (h : IsMemberOf turns w side) (h' : IsMemberOf turns w' side) : w = w' := by
  by_contra hne
  exact h'.2 w hne h.1

/-- 3. A two-valued reading is exchanged by a map exactly when the map turns it over. -/
theorem a_reading_is_exchanged_exactly_when_it_is_turned_over (T : X → X) (d : X → Bool) :
    Exchanges T (sidesOf d) ↔ ∀ x : X, d (T x) = !d x := by
  constructor
  · intro h x
    exact (h (!d x) x).mpr (Bool.not_not (d x)).symm
  · intro h s x
    show d (T x) = s ↔ d x = !s
    rw [h x]
    cases d x <;> cases s <;> decide

end APFSib.TieRuleGeneralThm
