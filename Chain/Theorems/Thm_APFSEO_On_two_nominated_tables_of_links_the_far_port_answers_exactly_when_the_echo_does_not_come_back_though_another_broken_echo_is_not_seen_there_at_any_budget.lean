/-
name: APFSEO_On_two_nominated_tables_of_links_the_far_port_answers_exactly_when_the_echo_does_not_come_back_though_another_broken_echo_is_not_seen_there_at_any_budget
title: On two nominated tables of links the far port answers exactly when the echo does not come back, though another broken echo is not seen there at any budget
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Can a broken echo decide when the ring turns?" (Closet apf-seo/time-echo-timing-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. near_residual, reachable_breaks, two_tables: which tables break the echo.
 2. seen: the port tells it, at four units.
 3. not_seen: the limit.
note: On the original serving trial with a supplied table of links. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_WhetherTheEchoComesBackAsItWent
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

open APFSib.Undoing APFPaper6.MarkGrid APFSib.Links

theorem near_residual :
    runRounds (nudgedTube 0 near) 2 (rho (runRounds (nudgedTube 0 near) 2 seedAtOrigin))
      ⟨0,0,1⟩ ≠ ⟨0,0,0,0⟩ := by decide +kernel

theorem reachable_breaks : ¬exactEcho (nudgedTube 0 near) := by
  intro e
  exact near_residual ((congrFun e ⟨0,0,1⟩).trans the_exact_echo_just_above_the_origin)

theorem two_tables (a : Bool) : exactEcho (table a) ↔ a = false := by
  cases a
  · exact iff_of_true (the_echo_under_the_tube_form 2 seedAtOrigin) rfl
  · exact iff_of_false reachable_breaks (by decide)

/-- The original broken echo is invisible to this receiver at every budget. -/
theorem not_seen (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2) :
    ¬exactEcho (nudgedTube 0 echo) ∧
    ∀ {t : Ctx} (v : Word APFOne.Fr gTwo t),
      InClassQO C gTwo (liftRoom tubeFormLinks (start site b named83))
        ⟨t,(wholeWord k).append v⟩ ↔
      InClassQO C gTwo (liftRoom (nudgedTube 0 echo) (start site b named83))
        ⟨t,(wholeWord k).append v⟩ := by
  exact ⟨one_quarter_turn_on_one_link_two_places_from_the_start_spoils_the_echo_after_two_rounds,
    fun v => Seeker.Link226.originalEcho C hc hr b k v⟩

/-- On the nominated two tables the port tells exactly whether the echo fails.
    This is a comparison of two trials with a common supplied link table. -/
theorem seen (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2) (a : Bool) :
    InClassQO C gTwo (liftRoom (table a) (start site b named83))
      ⟨gTwo,Seeker.Link226.readAt k⟩ ↔ ¬exactEcho (table a) ∧ 4 ≤ cap C gTwo := by
  obtain ⟨_,_,_,_,_,_,_,_,e,_⟩ := Seeker.Link226.named C hc hr b k a
  rw [e,two_tables]
  cases a <;> simp

end EchoTiming
