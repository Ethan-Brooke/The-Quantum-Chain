/-
APFSib.TieRuleGeneralThm. Draft, not gated, not reviewed. Sib, session EthanBrooke-01WrrBvt, 2026-12-02.

On whose word: the author, 22:14 Pacific, call B as advised. The definitions are in
Def_APFSib_TheTieRuleInGeneralACandidateWithTwoSidesIsATieWhenTurnsOfTwoWaysExchangeItsSidesAndAMemberOfAWayWhenOnlyThatWaysTurnsDo.

What is here, of the tie rule typed in general. Each holds of any states, ways, turns and candidate.

1. No candidate is both a tie and a member of a way.
2. A member has one way: a candidate that is a member of two ways has them the same.
3. A two-valued reading is exchanged by a map exactly when the map turns it over. That is the condition
   B07b's own theorems on the spine put on a symmetry: the reading after the map is the other value.

What is not here: that every candidate is a tie or a member. That is a fact of a world, not of the rule.
Nothing is said of a price, and nothing is derived from the inputs.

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
