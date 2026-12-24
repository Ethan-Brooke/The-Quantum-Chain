/-
name: APFSEO_ASecondCrossingAfterSomeChangesAndTheRunsThatCanFollowIt
title: A second crossing after some changes and the runs that can follow it
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When can the ring cross again?" (Closet apf-seo/time-causal-order-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: again, Path, EndsAt, Settles, fire, word, wordDec, fork. A response settles if it is bounded and has one end.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheNineStatesThatCanFollowAnEarlyCrossingAndHowManyChangesAreLeft
import Theorems.Thm_APFSEO_Crossed_back_after_three_of_its_four_changes_a_ring_has_two_orders_open_and_yet_one_end_since_every_run_of_changes_from_there_stops_at_one_settled_state_in_at_most_five

set_option autoImplicit false

namespace CausalOrder

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open OwnMotion

open CompletionStudy

open APFSib.E4AsWritten

/-- Cross once, allow k effective updates of an initially settled ring,
    then cross a second time. Keep that input fixed during the response. -/
def again (z : St) (k : ℕ) : St := CompletionStudy.flip (pulse k z)

/-- A run counted in effective moves. One move may refresh any nonempty
    subset of the unstable markers, as in Sib's row 451. -/
def Path (x : St) (n : ℕ) (y : Gates) : Prop :=
  ∃ r : ℕ → Gates, r 0 = x.2 ∧ (∀ i, i < n → TurnsSome x.1 (r i) (r (i+1))) ∧ r n = y

def EndsAt (x : St) (y : Gates) : Prop :=
  eightStep x.1 y = y ∧ ∃ n, Path x n y

/-- An actual response, a bound on every order, and one terminal state.
    No target output or quarter-turn is specified. -/
def Settles (x : St) : Prop :=
  ¬ held x ∧ ∃ (N : ℕ) (v : Gates), ∀ n y, Path x n y →
    n ≤ N ∧ (eightStep x.1 y = y → y = v)

/-- A single effective marker change. -/
def fire (s : Gates) (i : Fin 8) : Gates :=
  fun j => if j = i then !s j else s j

def word : St → List (Fin 8) → Gates → Prop
  | x, [], v => x.2 = v
  | x, i::l, v => TurnsSome x.1 x.2 (fire x.2 i) ∧ word (x.1,fire x.2 i) l v

instance wordDec (x : St) (l : List (Fin 8)) (v : Gates) : Decidable (word x l v) :=
  match l with
  | [] => inferInstanceAs (Decidable (x.2 = v))
  | i :: t =>
    letI := wordDec (x.1,fire x.2 i) t v
    letI : Decidable (TurnsSome x.1 x.2 (fire x.2 i)) := by unfold TurnsSome; infer_instance
    inferInstanceAs (Decidable (TurnsSome x.1 x.2 (fire x.2 i) ∧ word (x.1,fire x.2 i) t v))

def fork (z : St) (k : ℕ) :=
  EndsAt (again z k) z.2 ∧ EndsAt (again z k) (knock (knock z)).2

end CausalOrder
