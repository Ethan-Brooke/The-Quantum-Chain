/-
APFSib.TieRuleGeneral. Draft, not gated, not reviewed. Sib, session EthanBrooke-01WrrBvt, 2026-12-02.

On whose word: the author, 22:14 Pacific, to the five calls of this seat's tee-up of 22:08: "proc3eed as
advised". Call B as advised: the builder's rule in gauge form is the candidate, and it is to be typed in
general before any wording. This file is that typing, offered to the builder, whose rule it is.

The builder's rule is typed in the world of record, in that world's words. Here it is typed of anything:
some states, a candidate with two sides, each side with the states where it can be made, and for each way a
set of maps of the states, its turns. It names no price, no record and no world.

1. Exchanges: after the map, each side can be made exactly where the other could be made before.
2. TurnedBy: some turn of the way exchanges the candidate's sides.
3. IsTie: turns of two different ways exchange the candidate's sides.
4. IsMemberOf: a turn of the way exchanges its sides, and no turn of another way does.
5. sidesOf: the candidate of a two-valued reading, the form B07b's own theorems on the spine use.

These are definitions. Nothing here is derived from the inputs, and no wording is proposed for them.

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
