/-
name: APFSEO_TheNineBitsOfARingAndWhichOfThemTellThatItIsSettled
title: The nine bits of a ring and which of them tell that it is settled
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Does a crossing have to wait for the previous one to finish?" (Closet apf-seo/mobius-completion-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: bit, need, detector, ready, normalPath, move, trace, reachable, sufficient. On the ordinary path, and on every path.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_OneUnstableGateAndARuleThatCrossesTheInputOnlyWhenOneResponseOpens
import Theorems.Thm_APFSEO_If_at_most_one_gate_is_unstable_crossing_the_input_opens_one_single_response_exactly_when_the_ring_is_settled_and_a_ring_that_crosses_only_then_takes_a_knock_in_five_steps

set_option autoImplicit false

namespace CompletionStudy

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open OwnMotion

/-- Index 0 is the drive. Indices 1 through 8 are gates 0 through 7. -/
def bit (z : St) : Fin 9 → Bool := Fin.cases z.1 z.2

def need : Finset (Fin 9) := {0,2,6,7,8}

def detector (a b c d e : Bool) :=
  decide (d ≠ e ∧ b = (a && e) ∧ c = (a && d))

def ready (z : St) := detector z.1 (z.2 1) (z.2 5) (z.2 6) (z.2 7)

def normalPath (z : St) := held z ∨ ∃ x, held x ∧ ∃ k : Fin 4, z = pulse k.val x

def move (b : Bool) (x : St) := if b then flip x else refresh x

def trace (x : St) (l : List Bool) := l.foldl (fun s b => move b s) x

def reachable (z : St) := ∃ x, held x ∧ ∃ l, trace x l = z

def sufficient (P : St → Prop) (s : Finset (Fin 9)) :=
  ∀ x y, P x → P y → (∀ i ∈ s, bit x i = bit y i) → (held x ↔ held y)

end CompletionStudy
