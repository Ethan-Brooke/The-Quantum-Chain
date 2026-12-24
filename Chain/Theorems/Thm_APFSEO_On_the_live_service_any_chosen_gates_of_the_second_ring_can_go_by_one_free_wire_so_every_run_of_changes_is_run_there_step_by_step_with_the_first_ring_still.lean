/-
name: APFSEO_On_the_live_service_any_chosen_gates_of_the_second_ring_can_go_by_one_free_wire_so_every_run_of_changes_is_run_there_step_by_step_with_the_first_ring_still
title: On the live service any chosen gates of the second ring can go by one free wire, so every run of changes is run there step by step with the first ring still
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When can the ring cross again?" (Closet apf-seo/time-causal-order-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. masked, real_move: one step.
 2. each_move: a whole run, with the task kept at each cut.
note: On the original serving trial. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_AWireThatLetsOnlyChosenGatesOfTheSecondRingGo
import Theorems.Thm_APFSEO_Crossed_back_after_one_or_two_changes_or_after_three_from_two_of_the_four_starts_a_ring_can_end_in_either_of_two_settled_states_by_the_order_in_which_its_gates_go
import Theorems.Thm_APFSEO_After_a_paid_service_the_self_timed_wire_gives_one_common_turn_at_every_fifth_use_on_both_original_launches_and_beside_it_the_way_back_is_allowed_at_the_same_whole_bill
import Definitions.Def_APFSEO_ASecondCrossingAfterSomeChangesAndTheRunsThatCanFollowIt
import Definitions.Def_APFSEO_OneWireRepeated

set_option autoImplicit false

namespace CausalOrder

open LawsOfForm APFPaper1.Continuation APFOne

open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf knockSecondWire)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Domain089 (context89 afterService89 serveThenSettle89)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open APFPaper5.K1.SideAndRing (held)

open APFOne.TurnWriter

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Pair083 (named83)

open Seeker.Price086 (bill86)

open Seeker.Knock132 Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Meet317

open APFBuilder.OccupantRebuilt (ringsOf ofMarks)

open RawRotation (PairState)

open WireCheck (tracks raw raw_out)

open ReentryStudy OwnMotion ServedStudy CompletionStudy

open APFSib.E4AsWritten (TurnsSome)

open APFPaper5.K1.SideAndRing (knock St)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

theorem masked (p : Active C hr x w s) (q : Fin 8 → Bool) :
    let t := runAt (gate (mask q)) s
    let z := bank s.2 1
    bank t.2 0 = bank s.2 0 ∧
    bank t.2 1 = (z.1,fun i => if q i then eightStep z.1 z.2 i else z.2 i) := by
  change bank (runWire WireCheck.G.dims (gate (mask q)) s.2) 0 = _ ∧
    bank (runWire WireCheck.G.dims (gate (mask q)) s.2) 1 = _
  rw [guarded_reads _ _ p.2,guarded_reads _ _ p.2]
  constructor
  · apply Prod.ext
    · rfl
    · funext k
      fin_cases k <;> rfl
  · apply Prod.ext
    · rfl
    · funext k
      have eq : (bank (runWire WireCheck.G.dims (mask q) s.2) 1).2 k =
          (bank (runWire WireCheck.G.dims (part (q k)) s.2) 1).2 k := by
        fin_cases k <;> rfl
      rw [eq]
      dsimp only
      cases q k
      · rw [show part false = idle from rfl,idle_reads]; rfl
      · rw [show part true = refreshAt 1 from rfl,refresh_reads]; rfl

theorem real_move (p : Active C hr x w s) (a : Bool) (u v : Gates) (h : bank s.2 1 = (a,u))
    (m : TurnsSome a u v) :
    let t := runAt (gate (selectMove u v)) s
    bank t.2 0 = bank s.2 0 ∧ bank t.2 1 = (a,v) := by
  obtain ⟨e,g⟩ := masked p (fun i => decide (v i ≠ u i))
  refine ⟨e,g.trans ?_⟩
  rw [h]
  refine Prod.ext rfl (funext fun i => ?_)
  change (if decide (v i ≠ u i) then eightStep a u i else u i) = v i
  by_cases t : v i = u i
  · simp [t]
  · rw [if_pos (decide_eq_true t)]
    exact ((m.2 i).resolve_left t).symm

/-- One legal list of original mark wires per specified sequence of subsets.
    At every prefix the other bank is unchanged and the data bank tracks the run. -/
theorem each_move (p : Active C hr x w s) (a : Bool) (r : ℕ → Gates)
    (h : bank s.2 1 = (a,r 0)) (n : ℕ) (m : ∀ i, i < n → TurnsSome a (r i) (r (i+1))) :
    let t := actW s (actual r n)
    bank t.2 0 = bank s.2 0 ∧ bank t.2 1 = (a,r n) := by
  induction n with
  | zero => exact ⟨rfl,h⟩
  | succ i ih =>
    obtain ⟨u,v⟩ := ih (fun j hj => m j (by omega))
    have step := real_move (all_prefixes p (actual r i)).2 a _ _ v (m i (by omega))
    have e : actual r (i+1) = actual r i ++ [selectMove (r i) (r (i+1))] := by
      simp only [actual,List.range_succ,List.map_append,List.map_cons,List.map_nil]
    rw [e]
    simp only [actW,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact ⟨step.1.trans u,step.2⟩

end CausalOrder
