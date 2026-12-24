/-
name: APFSEO_TheStateWithAllGatesBlankAndHistoriesThatShutItOut
title: The state with all gates blank and histories that shut it out
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When can the ring cross again?" (Closet apf-seo/time-causal-order-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: dark, canLoop, batch, checks, Responsive. Nothing is asked of the end or of the order.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_AWireThatCrossesAsSoonAsTheSignalAllows
import Theorems.Thm_APFSEO_One_wire_that_reads_that_signal_and_crosses_as_early_as_is_safe_takes_a_ring_half_a_turn_in_nine_uses_again_and_again_on_the_paid_service_with_no_new_charge

set_option autoImplicit false

namespace CausalOrder

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open OwnMotion

open CompletionStudy

open APFSib.E4AsWritten

/-- If every gate is blank, full refresh produces a strict two-cycle
    at either fixed drive. -/
def dark : Gates := fun _ => false

def canLoop (x : St) : Prop := ∃ n, Path x n dark

def batch (u : Gates) (s : List (Fin 8)) : Gates :=
  fun i => if i ∈ s then !u i else u i

def checks (x : St) : List (List (Fin 8)) → Bool
  | [] => decide (x.2 = dark)
  | s::l =>
    let v := batch x.2 s
    decide (v ≠ x.2 ∧ ∀ i, v i = x.2 i ∨ v i = eightStep x.1 x.2 i) &&
      checks (x.1,v) l

/-- A history with no target, no clock, and no assumption about
    uniqueness of either the next marker or the terminal state. -/
inductive Responsive (u : St) : ℕ → Bool → St → Prop where
  | start : held u → Responsive u 0 true u
  | gate {n : ℕ} {p : Bool} {x : St} {v : Gates} :
      Responsive u n p x → TurnsSome x.1 x.2 v → Responsive u n true (x.1,v)
  | cross {n : ℕ} {x : St} :
      Responsive u n true x → ¬ held (CompletionStudy.flip x) →
      ¬ canLoop (CompletionStudy.flip x) → Responsive u (n+1) false (CompletionStudy.flip x)

end CausalOrder
