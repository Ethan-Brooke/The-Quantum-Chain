/-
name: APFSEO_After_a_paid_service_the_self_timed_wire_gives_one_common_turn_at_every_fifth_use_on_both_original_launches_and_beside_it_the_way_back_is_allowed_at_the_same_whole_bill
title: After a paid service the self timed wire gives one common turn at every fifth use on both original launches, and beside it the way back is allowed at the same whole bill
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Does a crossing have to wait for the previous one to finish?" (Closet apf-seo/mobius-completion-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. runs_locally, every_fifth, service_clock, returned: settled exactly at the fifths.
 2. two_choices_at_launch: the two on one launch.
note: On the original serving trial. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_OneWireRepeated
import Theorems.Thm_APFSEO_One_wire_that_reads_five_cells_of_each_ring_and_then_either_crosses_or_goes_a_round_makes_both_rings_take_a_knock_in_every_five_uses_with_no_count_given
import Theorems.Thm_APFSEO_After_a_paid_service_a_list_of_twelve_free_wires_that_crosses_the_second_rings_input_early_takes_it_one_quarter_turn_back_and_at_that_crossing_the_next_change_is_not_fixed
import Definitions.Def_APFSEO_AWireThatFindsOutWhetherARingIsSettledAndThenCrossesOrGoesARound
import Definitions.Def_APFSEO_TheListOfTwelveMovesWithTwoEarlyCrossings

set_option autoImplicit false

namespace CompletionStudy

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

open ReentryStudy OwnMotion ServedStudy

open APFPaper5.K1.SideAndRing (knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

theorem runs_locally (p : paid C hr x w s) (i : Fin 2) (n : ℕ) :
    bank (actW s (repeatWire n)).2 i = CompletionStudy.tick^[n] (bank s.2 i) := by
  have start : held (bank s.2 i) := by
    fin_cases i
    · exact p.2.2.1.2.2 0
    · exact p.2.2.1.2.2 1
  induction n with
  | zero => rfl
  | succ n ih =>
    have sn : repeatWire (n+1) = repeatWire n ++ [chooseBoth] := by
      rw [repeatWire,repeatWire,List.replicate_add]
      rfl
    have l := (all_prefixes (start_active p) (repeatWire n)).2.2
    have a : normalPath (bank (actW s (repeatWire n)).2 i) := by
      rw [ih]
      exact gate_cycle _ start _
    rw [sn,actW,List.foldl_append]
    change bank (runWire WireCheck.G.dims (gate chooseBoth) (actW s (repeatWire n)).2) i = _
    rw [one_tick _ _ l a,ih,Function.iterate_succ_apply']

theorem every_fifth (z : APFPaper5.K1.SideAndRing.St) (h : held z) (n : ℕ) :
    held (CompletionStudy.tick^[n] z) ↔ n % 5 = 0 := by
  obtain ⟨e,a⟩ := complete_cycles z h (n / 5)
  have split : n = n%5 + 5*(n/5) := by omega
  conv_lhs => rw [split,Function.iterate_add_apply,e]
  have bound : n % 5 < 5 := by omega
  generalize n % 5 = r at bound ⊢
  cases r with
  | zero => exact iff_of_true a rfl
  | succ k =>
    apply iff_of_false _ (Nat.succ_ne_zero _)
    exact ((first_return _ a).2 k (by omega)).1

theorem service_clock (p : paid C hr x w s) (n : ℕ) :
    let l := repeatWire n
    let u := actW s l
    Executes step (appendW l) s u ∧ charge (appendW l) = ∅ ∧
    Active C hr x (w.append (appendW l)) u ∧
    (paid C hr x (w.append (appendW l)) u ↔ n%5 = 0) := by
  obtain ⟨r,a⟩ := all_prefixes (start_active p) (repeatWire n)
  refine ⟨r,suffix_empty _,a,?_⟩
  rw [paid_iff a,runs_locally p,runs_locally p,
    every_fifth (bank s.2 0) (p.2.2.1.2.2 0),every_fifth (bank s.2 1) (p.2.2.1.2.2 1),and_self]

theorem returned (p : paid C hr x w s) (n : ℕ) :
    let l := repeatWire (5*n)
    let u := actW s l
    paid C hr x (w.append (appendW l)) u ∧
    raw u.2 = advance^[n] (raw s.2) ∧
    RawRotation.relative (raw u.2) = RawRotation.relative (raw s.2) := by
  have a : held (bank s.2 0) := p.2.2.1.2.2 0
  have b : held (bank s.2 1) := p.2.2.1.2.2 1
  have eq : raw (actW s (repeatWire (5*n))).2 = advance^[n] (raw s.2) := by
    rw [← pair_reads, runs_locally p,runs_locally p,(complete_cycles _ a n).1,
      (complete_cycles _ b n).1]
    induction n with
    | zero => exact pair_reads _
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply' knock,
        Function.iterate_succ_apply' advance,pair_knock _ _ (complete_cycles _ a n).2
        (complete_cycles _ b n).2,ih]
  refine ⟨(service_clock p (5*n)).2.2.2.mpr (by omega),eq,?_⟩
  rw [eq]
  exact RawRotation.co_rotate _ n

theorem two_choices_at_launch (C : NNReal) (hc : 1 ≤ C) (b : Bool) :
    let s := afterService89 named83
    let x := start site b named83
    let h := Seeker.Prediction312.respects hc
    let w := serveThenSettle89
    paid C h x (w.append (appendW (repeatWire 5))) (actW s (repeatWire 5)) ∧
    paid C h x (w.append (appendW (prefixW 12))) (actW s (prefixW 12)) :=
  ⟨(returned (named_start C hc b) 1).1,(reverse_return (named_start C hc b)).1⟩

end CompletionStudy
