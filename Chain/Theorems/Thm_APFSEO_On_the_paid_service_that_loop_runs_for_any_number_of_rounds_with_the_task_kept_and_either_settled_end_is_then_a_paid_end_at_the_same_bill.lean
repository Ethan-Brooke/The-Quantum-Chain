/-
name: APFSEO_On_the_paid_service_that_loop_runs_for_any_number_of_rounds_with_the_task_kept_and_either_settled_end_is_then_a_paid_end_at_the_same_bill
title: On the paid service that loop runs for any number of rounds with the task kept, and either settled end is then a paid end at the same bill
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What has to survive a turn?" (Closet apf-seo/time-retaining-phase-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. actual_masks, service_probe, entry, run_spins, track_spins, after_entry, act_append: the wires.
 2. service_cycle: the task is kept, and the ring is not settled.
 3. both_exits: the way out by one list or by another.
note: On the original serving trial. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheWiresIntoTheLoopRoundItAndOutOfIt
import Theorems.Thm_APFSEO_Crossed_back_at_the_first_chance_and_then_refreshed_all_together_two_starts_half_a_turn_apart_come_to_the_same_state_and_yet_both_outputs_go_on_changing_at_every_round
import Definitions.Def_APFSEO_TheLoopOfTwoStatesWithAllGatesAlikeAndTheWaysOutOfIt

set_option autoImplicit false

namespace PhaseRetention

open CausalOrder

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

open APFSib.Basement (HeldOnD ReEnters)

open WireCheck (Mem G)

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

theorem actual_masks (a : Active C hr x w s) (l : List (Fin 8 → Bool)) :
    let t := actW s (fixedW l)
    bank t.2 0 = bank s.2 0 ∧ bank t.2 1 = applyList l (bank s.2 1) := by
  induction l generalizing s w with
  | nil => exact ⟨rfl,rfl⟩
  | cons q l ih =>
    let t := runAt (gate (mask q)) s
    obtain ⟨j,k⟩ := ih (one_active a (mask q))
    have a' : bank t.2 1 = update q (bank s.2 1) := (masked a q).2
    exact ⟨j.trans (masked a q).1,k.trans (congrArg (applyList l) a')⟩

theorem service_probe (a : Active C hr x w s) (b : Bool) :
    let l := fixedW (probe b)
    let t := actW s l
    Executes step (appendW l) s t ∧ charge (appendW l) = ∅ ∧
    Active C hr x (w.append (appendW l)) t ∧
    bank t.2 0 = bank s.2 0 ∧ bank t.2 1 = applyList (probe b) (bank s.2 1) :=
  ⟨(all_prefixes a _).1,suffix_empty _,(all_prefixes a _).2,actual_masks a _⟩

theorem act_append (s : Room) (j l : List Lead) :
    actW s (j ++ l) = actW (actW s j) l := List.foldl_append

theorem entry (p : paid C hr x w s) :
    bank (actW s enter).2 0 = bank s.2 0 ∧ bank (actW s enter).2 1 = phase (bank s.2 1).1 := by
  obtain ⟨u,v⟩ := at_cross p 1 (by decide)
  obtain ⟨f,g⟩ := actual_masks (all_prefixes (start_active p) (crossAt 1)).2
    (List.replicate 4 full)
  rw [enter,act_append]
  refine ⟨f.trans u,g.trans ?_⟩
  rw [v]
  exact (erase (bank s.2 1) (p.2.2.1.2.2 1)).1

theorem run_spins (s : Room) (n : ℕ) : actW s (repeatFull n) = spin^[n] s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [repeatFull,List.replicate_succ,Function.iterate_succ_apply]
    exact ih (spin s)

theorem track_spins (a : Active C hr x w s) (n : ℕ) :
    bank (spin^[n] s).2 0 = bank s.2 0 ∧ bank (spin^[n] s).2 1 = refresh^[n] (bank s.2 1) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have t := (all_prefixes a (repeatFull n)).2
    rw [run_spins] at t
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' refresh]
    exact ⟨(masked t full).1.trans ih.1,(masked t full).2.trans (congrArg refresh ih.2)⟩

theorem after_entry (p : paid C hr x w s) (n : ℕ) :
    bank (actW s (stay n)).2 0 = bank s.2 0 ∧
    bank (actW s (stay n)).2 1 = refresh^[n] (phase (bank s.2 1).1) := by
  rw [stay,act_append,run_spins]
  obtain ⟨u,v⟩ := track_spins (all_prefixes (start_active p) enter).2 n
  exact ⟨u.trans (entry p).1,v.trans (congrArg (refresh^[n]) (entry p).2)⟩

/-- Every finite excursion executes. The full paid predicate also asks
    that both rings be settled. That stronger predicate fails in the loop. -/
theorem service_cycle (p : paid C hr x w s) (n : ℕ) :
    let l := stay n
    let t := actW s l
    Executes step (appendW l) s t ∧ charge (appendW l) = ∅ ∧
    Active C hr x (w.append (appendW l)) t ∧
    ¬ paid C hr x (w.append (appendW l)) t ∧
    bank t.2 0 = bank s.2 0 ∧ inLoop (bank t.2 1) := by
  obtain ⟨r,a⟩ := all_prefixes (start_active p) (stay n)
  obtain ⟨e,f⟩ := after_entry p n
  have h : inLoop (bank (actW s (stay n)).2 1) := by
    rw [f]
    exact trapped _ (cycle_start _) _
  exact ⟨r,suffix_empty _,a,fun d => (cycle_step _ h).2.1 ((paid_iff a).mp d).2,e,h⟩

theorem both_exits (p : paid C hr x w s) (n : ℕ) (b : Bool) :
    let l := leave n b
    let t := actW s l
    Executes step (appendW l) s t ∧ charge (appendW l) = ∅ ∧
    paid C hr x (w.append (appendW l)) t ∧
    bank t.2 0 = bank s.2 0 ∧ bank t.2 1 = exitState (bank s.2 1).1 b := by
  obtain ⟨r,a⟩ := all_prefixes (start_active p) (leave n b)
  obtain ⟨d,e⟩ := after_entry p (2*n)
  rw [laps _ (cycle_start _)] at e
  have h : bank (actW s (leave n b)).2 0 = bank s.2 0 ∧
      bank (actW s (leave n b)).2 1 = exitState (bank s.2 1).1 b := by
    rw [leave,act_append]
    obtain ⟨f,g⟩ := actual_masks (all_prefixes (start_active p) (stay (2*n))).2 (exitList b)
    refine ⟨f.trans d,g.trans ?_⟩
    rw [e]
    exact (exit_values _ _).1
  refine ⟨r,suffix_empty _,(paid_iff a).mpr ?_,h⟩
  rw [h.1,h.2]
  exact ⟨p.2.2.1.2.2 0,(exit_values _ _).2.1⟩

end PhaseRetention
