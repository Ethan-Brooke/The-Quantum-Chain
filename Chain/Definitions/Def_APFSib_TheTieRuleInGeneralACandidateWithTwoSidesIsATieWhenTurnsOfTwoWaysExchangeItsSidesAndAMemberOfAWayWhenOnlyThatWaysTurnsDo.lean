/-
APF Foundation Ledger — definition node (Sib, 2026-12-02; master header 2026-12-10; not gated, not reviewed)
name: APFSib_TheTieRuleInGeneralACandidateWithTwoSidesIsATieWhenTurnsOfTwoWaysExchangeItsSidesAndAMemberOfAWayWhenOnlyThatWaysTurnsDo
title: The tie rule in general: a candidate with two sides is a tie when turns of two ways exchange its sides, and a member of a way when only that way's turns do
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-02 22:14 Pacific ("proc3eed as advised", call B): the builder's rule in
 gauge form, typed in general before any wording.
status: SUPPLIED definitions, of any states, candidate and ways. Nothing here is an input.
statement: Exchanges: after a map, each side can be made exactly where the other could be made before. TurnedBy:
 some turn of the way exchanges the candidate's sides. IsTie: turns of two different ways do. IsMemberOf: a
 turn of the way does and no turn of another way does. sidesOf: the candidate of a two-valued reading.
note: The builder's rule, typed of anything; it names no price, no record and no world. No wording is
 proposed.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Data.Set.Basic

set_option autoImplicit false

namespace APFSib.TieRuleGeneral

universe u v

variable {X : Type u} {W : Type v}

/-- 1. A map of the states exchanges the two sides of a candidate: after it, each side can be made exactly
where the other could be made before. `side s x` says that side `s` can be made at the state `x`. -/
def Exchanges (T : X → X) (side : Bool → X → Prop) : Prop :=
  ∀ (s : Bool) (x : X), side s (T x) ↔ side (!s) x

/-- 2. Some turn of the way `w` exchanges the candidate's sides. `turns w` is the set of that way's turns. -/
def TurnedBy (turns : W → Set (X → X)) (w : W) (side : Bool → X → Prop) : Prop :=
  ∃ T ∈ turns w, Exchanges T side

/-- 3. The tie rule: a candidate is a tie when turns of two different ways exchange its sides. -/
def IsTie (turns : W → Set (X → X)) (side : Bool → X → Prop) : Prop :=
  ∃ w w' : W, w ≠ w' ∧ TurnedBy turns w side ∧ TurnedBy turns w' side

/-- 4. A candidate is a member of the way `w` when a turn of `w` exchanges its sides and no turn of another
way does. -/
def IsMemberOf (turns : W → Set (X → X)) (w : W) (side : Bool → X → Prop) : Prop :=
  TurnedBy turns w side ∧ ∀ w' : W, w' ≠ w → ¬ TurnedBy turns w' side

/-- 5. The candidate of a two-valued reading: side `s` can be made where the reading says `s`. -/
def sidesOf (d : X → Bool) : Bool → X → Prop := fun s x => d x = s

end APFSib.TieRuleGeneral
