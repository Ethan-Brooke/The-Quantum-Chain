/-
name: APFSEO_When_one_word_runs_from_two_rooms_it_runs_as_well_from_the_grid_of_the_one_with_the_marks_of_the_other_so_a_word_of_grid_steps_alone_cannot_tell_two_orders_of_a_ring
title: When one word runs from two rooms it runs as well from the grid of the one with the marks of the other, so a word of grid steps alone cannot tell two orders of a ring
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Can a broken echo decide when the ring turns?" (Closet apf-seo/time-echo-timing-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. crossedStep, crossed: grid and marks go side by side.
 2. grid_run, grid_iff: a word of grid steps goes by the grid.
note: On the original serving trial with a supplied table of links. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_WordsMadeOfGridStepsAlone
import Theorems.Thm_APFSEO_A_return_that_one_hold_gives_with_a_fixed_ring_for_reference_changes_nothing_or_is_half_a_turn_and_the_third_mark_re_enters_exactly_in_the_second_case
import Definitions.Def_APFSEO_AReturnThatOneHoldGivesForEverySettledStart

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

/-- Every successful fixed linked program can be run with the grid from
    one of its starts and the mark memory from another successful start. -/
theorem crossedStep {g h : Ctx} (f : Fr g h) {y z : StQ g} {r t : StQ h}
    (a : stepQO g h f y r) (b : stepQO g h f z t) :
    stepQO g h f (y.1,z.2) (r.1,t.2) := by
  obtain ⟨u,rfl⟩ := a
  obtain ⟨v,rfl⟩ := b
  cases f with
  | grid => exact ⟨u,rfl⟩
  | marks => exact ⟨v,rfl⟩
  | knockBoth => exact ⟨trivial,rfl⟩

theorem crossed {g h : Ctx} (v : Word Fr g h) {y z : StQ g} {r t : StQ h}
    (a : Executes stepQO v y r) (b : Executes stepQO v z t) :
    Executes stepQO v (y.1,z.2) (r.1,t.2) := by
  induction v with
  | nil => cases a; cases b; rfl
  | cons f v ih =>
    obtain ⟨_,p,q⟩ := a
    obtain ⟨_,u,l⟩ := b
    exact ⟨_,crossedStep f p u,ih q l⟩

theorem grid_run {g h : Ctx} (v : Word Fr g h) (d : gridOnly v = true)
    {y z : StQ g} {r : StQ h} (same : y.1 = z.1) (a : Executes stepQO v y r) :
    ∃ t, Executes stepQO v z t ∧ r.1 = t.1 := by
  induction v with
  | nil => cases a; exact ⟨z,rfl,same⟩
  | cons f v ih =>
    obtain ⟨hf,hv⟩ := Bool.and_eq_true_iff.mp d
    obtain ⟨m,⟨u,rfl⟩,l⟩ := a
    obtain ⟨yg,ym⟩ := y
    obtain ⟨zg,zm⟩ := z
    change yg = zg at same
    subst zg
    cases f with
    | grid g op =>
      obtain ⟨t,x,e⟩ := ih hv (y := actQO (.grid g op) (yg,ym)) (z := actQO (.grid g op) (yg,zm)) rfl l
      exact ⟨t,⟨_,⟨u,rfl⟩,x⟩,e⟩
    | marks => cases hf
    | knockBoth => cases hf

theorem grid_iff {g h : Ctx} (v : Word Fr g h) (d : gridOnly v = true)
    {y z : StQ g} (same : y.1 = z.1) :
    (∃ t, Executes stepQO v y t) ↔ ∃ t, Executes stepQO v z t := by
  constructor
  · rintro ⟨t,a⟩
    obtain ⟨u,b,_⟩ := grid_run v d same a
    exact ⟨u,b⟩
  · rintro ⟨t,a⟩
    obtain ⟨u,b,_⟩ := grid_run v d same.symm a
    exact ⟨u,b⟩

end EchoTiming
