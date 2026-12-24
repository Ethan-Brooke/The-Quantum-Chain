/-
name: APFSEO_Any_rule_of_the_present_state_can_be_run_on_both_rings_of_the_paid_service_and_two_equal_rings_under_a_rule_that_treats_them_alike_stay_equal
title: Any rule of the present state can be run on both rings of the paid service, and two equal rings under a rule that treats them alike stay equal
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Common rotation of the raw form" (Closet apf-seo/time-common-rotation-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. lifted, live, compare_at, boundary: one free wire for each step, and paid when both are settled.
 2. diagonal_run, autonomous: with one crossing of the drive in each return, equal rings take the ordinary turn together.
note: On the original serving trial. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_ARuleRunOnBothRingsAndWhatIsThenPaid
import Theorems.Thm_APFSeeker_For_every_table_that_sends_the_eighteen_cells_to_new_ones_there_is_one_free_wire_on_the_live_service_that_does_it_with_the_listed_cells_and_the_grid_as_they_were
import Theorems.Thm_APFSEO_If_a_ring_goes_by_a_rule_of_its_present_state_and_from_every_settled_start_comes_to_rest_with_its_drive_crossed_a_single_time_the_rule_is_the_ordinary_turn_of_five_steps
import Definitions.Def_APFSeeker_TheEighteenCellsAsATableAndTheExpressionOfATable
import Definitions.Def_APFSEO_ARuleOfThePresentStateAndAReturnWithOneCrossingOfTheDrive

set_option autoImplicit false

namespace RawOrbit

open PhaseRetention

open Blank362 (branch offered available answer sameFutures forecast_ready)

open APFSib.HeldRingWorld (Hold)

open CausalOrder

open LawsOfForm APFPaper1.Continuation

open APFOne hiding St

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

open Seeker.Prediction312 (respects)

open Seeker.Families090 (cellTest90 cellTestKeys90 cellTestRuns90)

variable {C : NNReal} {hr : Respects C} {x s t : Room} {w v : Local}

open Balance365 (Policy control Future pair profile_iff universal)

theorem lifted (f : St → St) (p : paid C hr x w s) (n : ℕ) :
    (roomAt s f n).1 = s.1 ∧ pair (roomAt s f n) =
      (f^[n] (bank s.2 0),f^[n] (bank s.2 1)) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    have a := (all_prefixes (start_active p) (wires f k)).2
    obtain ⟨_,_,g,_,b⟩ := universal (together f) a
    have h : roomAt s f (k+1) = Balance365.put (roomAt s f k) (control (together f)) := by
      unfold roomAt wires actW
      rw [List.replicate_add,List.foldl_append]
      rfl
    rw [h,Function.iterate_succ_apply',Function.iterate_succ_apply' f k (bank s.2 1)]
    exact ⟨g.trans ih.1,b.trans (congrArg (together f) ih.2)⟩

theorem live (f : St → St) (p : paid C hr x w s) (n : ℕ) :
    Executes step (appendW (wires f n)) s (roomAt s f n) ∧
    charge (appendW (wires f n)) = ∅ ∧ Active C hr x (wordAt w f n) (roomAt s f n) := by
  obtain ⟨r,b⟩ := all_prefixes (start_active p) (wires f n)
  exact ⟨r,suffix_empty _,b⟩

theorem compare_at (f g : St → St) (p : paid C hr x w s) (m n : ℕ) :
    Future C x (wordAt w f m) x (wordAt w g n) ↔
      (f^[m] (bank s.2 0),f^[m] (bank s.2 1)) =
      (g^[n] (bank s.2 0),g^[n] (bank s.2 1)) := by
  obtain ⟨q,r⟩ := lifted f p m
  obtain ⟨i,j⟩ := lifted g p n
  rw [profile_iff (live f p m).2.2 (live g p n).2.2 (q.trans i.symm),r,j]

theorem boundary (f : St → St) (p : paid C hr x w s) (m : ℕ) :
    settledBill C hr x w s f m ↔
      held (f^[m] (bank s.2 0)) ∧ held (f^[m] (bank s.2 1)) := by
  have b := (lifted f p m).2
  have u : bank (roomAt s f m).2 0 = f^[m] (bank s.2 0) := congrArg Prod.fst b
  have v : bank (roomAt s f m).2 1 = f^[m] (bank s.2 1) := congrArg Prod.snd b
  rw [← u,← v,← paid_iff (live f p m).2.2]
  exact ⟨fun h => h.1,fun h => ⟨h,h.2.2.2.1,h.2.2.2.2.1⟩⟩

theorem diagonal_run {F : Policy} (e : exchange F) (a : St) (n : ℕ) :
    F^[n] (a,a) = ((onEqual F)^[n] a,(onEqual F)^[n] a) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
    have same (z : St) : F (z,z) = (F (z,z)).swap := e (z,z)
    have eq := congrArg Prod.snd (same ((onEqual F)^[k] a))
    exact Prod.ext rfl eq

theorem autonomous {F : Policy} (e : exchange F)
    (loc : ∀ z, allowed z (onEqual F z)) (c : clean (onEqual F))
    (a : St) (ha : held a) (n : ℕ) :
    F^[n] (a,a) = (CompletionStudy.tick^[n] a,CompletionStudy.tick^[n] a) ∧
    F^[5*n] (a,a) = (knock^[n] a,knock^[n] a) := by
  rw [diagonal_run e,diagonal_run e,clean_is_rotation loc c a ha n,
    clean_is_rotation loc c a ha (5*n),(complete_cycles a ha n).1]
  exact ⟨rfl,rfl⟩

end RawOrbit
