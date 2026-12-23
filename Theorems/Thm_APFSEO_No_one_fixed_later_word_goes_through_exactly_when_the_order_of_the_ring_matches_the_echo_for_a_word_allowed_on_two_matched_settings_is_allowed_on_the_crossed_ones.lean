/-
name: APFSEO_No_one_fixed_later_word_goes_through_exactly_when_the_order_of_the_ring_matches_the_echo_for_a_word_allowed_on_two_matched_settings_is_allowed_on_the_crossed_ones
title: No one fixed later word goes through exactly when the order of the ring matches the echo, for a word allowed on two matched settings is allowed on the crossed ones
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Can a broken echo decide when the ring turns?" (Closet apf-seo/time-echo-timing-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. grid_fixed, grid_blind: what a word of grid steps can see.
 2. rectangle, no_match: the limit, for every typed word.
 3. mark_separates: a question of the marks does tell the orders apart, whatever the links.
note: On the original serving trial with a supplied table of links. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_WhetherALaterWordIsAllowedForATableAndAnOrder
import Theorems.Thm_APFSEO_With_any_table_of_links_laid_on_the_two_orders_of_the_second_ring_run_after_the_service_at_the_same_whole_bill_and_gate_three_still_tells_them_apart
import Theorems.Thm_APFSEO_When_one_word_runs_from_two_rooms_it_runs_as_well_from_the_grid_of_the_one_with_the_marks_of_the_other_so_a_word_of_grid_steps_alone_cannot_tell_two_orders_of_a_ring
import Definitions.Def_APFSEO_TheTwoOrdersAfterAnEarlyCutAndTheRoomWithLinksLaidOnIt
import Definitions.Def_APFSEO_WordsMadeOfGridStepsAlone

set_option autoImplicit false

namespace EchoTiming

open PhaseRetention

open Blank362 (branch offered available answer sameFutures forecast_ready)

open APFSib.HeldRingWorld (Hold)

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

open APFPaper6 APFPaper6.TurnRule3 APFOne.Quarter

open APFOne.TubeForm (tubeFormLinks)

open APFSib.Undoing (nudgedTube)

open Seeker.TrialField140 (liftRoom)

open Seeker.Trial142 (served reached flight)

open Seeker.Link226 (near echo table arrive finish)

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

open Seeker.Prediction312 (respects)

open Blank362 (screen interruption early)

open Seeker.Families090 (cellTestKeys90)

open Seeker.TrialField140 (noFirst liftRun)

theorem grid_fixed (L : LinksQ) (k : Fin 2) (o : Bool) :
    (liftRoom L (cut k o)).1 = (liftRoom L (served k)).1 := by
  have a := fixed k o
  exact congrArg (fun y => (liftRoom L (y,(cut k o).2)).1) a

/-- Every typed grid-only continuation has the same admission on either
    order, including the cost of the prefix. -/
theorem grid_blind (hc : 1 ≤ C) (b : Bool) (k : Fin 2) {t : Ctx} (v : Word Fr gTwo t)
    (d : gridOnly v = true) (L : LinksQ) (o : Bool) :
    allowed C b k v L o ↔
      InClassQO C gTwo (launch L b) ⟨t,(wholeWord k).append v⟩ := by
  have base := ((Seeker.TrialField140.named C hc (respects hc) b k).2 L).2.2 v
  have u := (linked hc b k o L).2.2.2.2.2 v
  exact u.trans ((and_congr (grid_iff v d (grid_fixed L k o)) Iff.rfl).trans base.symm)

/-- If one fixed continuation accepts two diagonal settings it accepts
    both crossed settings as well. Marks, coupled knocks and grid tests
    are all allowed in this continuation. -/
theorem rectangle (hc : 1 ≤ C) (b : Bool) (k : Fin 2) {t : Ctx} (v : Word Fr gTwo t)
    {L R : LinksQ} {o p : Bool} (x : allowed C b k v L o) (y : allowed C b k v R p) :
    allowed C b k v L p := by
  obtain ⟨⟨s,a⟩,cost⟩ := ((linked hc b k o L).2.2.2.2.2 v).mp x
  obtain ⟨⟨u,f⟩,_⟩ := ((linked hc b k p R).2.2.2.2.2 v).mp y
  apply ((linked hc b k p L).2.2.2.2.2 v).mpr
  have ans := crossed v a f
  rw [(grid_fixed L k o).trans (grid_fixed L k p).symm] at ans
  exact ⟨⟨_,ans⟩,cost⟩

theorem no_match (hc : 1 ≤ C) (b : Bool) (k : Fin 2) {t : Ctx} (v : Word Fr gTwo t)
    (f : Bool → Bool) (diff : f false ≠ f true) :
    ¬ ∀ a o, allowed C b k v (table a) o ↔ o = f a := by
  intro h
  exact diff.symm ((h false (f true)).mp
    (rectangle hc b k v ((h false (f false)).mpr rfl) ((h true (f true)).mpr rfl)))

theorem mark_separates (hc : 1 ≤ C) (b : Bool) (k : Fin 2) (L : LinksQ) :
    ¬ (allowed C b k screen L false ↔ allowed C b k screen L true) := by
  intro eq
  exact (both hc b k).2 ((linked_answer hc b k false L).symm.trans
    (eq.trans (linked_answer hc b k true L)))

end EchoTiming
