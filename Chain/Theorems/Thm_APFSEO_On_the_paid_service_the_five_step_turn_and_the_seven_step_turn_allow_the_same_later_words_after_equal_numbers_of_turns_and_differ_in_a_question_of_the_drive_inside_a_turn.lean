/-
name: APFSEO_On_the_paid_service_the_five_step_turn_and_the_seven_step_turn_allow_the_same_later_words_after_equal_numbers_of_turns_and_differ_in_a_question_of_the_drive_inside_a_turn
title: On the paid service the five step turn and the seven step turn allow the same later words after equal numbers of turns, and differ in a question of the drive inside a turn
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Common rotation of the raw form" (Closet apf-seo/time-common-rotation-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. two_rules, prices, compare_turns, raw_action: at settled cuts.
 2. drive_exact, internal_read: inside the turn, where all sixteen gates agree and the drives do not.
note: So nothing that is asked at settled cuts picks the one crossing. On the original serving trial. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheQuestionOfTheFirstRingsDrive
import Theorems.Thm_APFSEO_Any_rule_of_the_present_state_can_be_run_on_both_rings_of_the_paid_service_and_two_equal_rings_under_a_rule_that_treats_them_alike_stay_equal
import Theorems.Thm_APFSEO_Another_rule_of_the_present_state_makes_the_same_quarter_turn_in_seven_steps_crossing_the_drive_twice_more_on_the_way_with_the_same_gates_changed_in_the_same_order
import Theorems.Thm_APFSEO_Two_settled_rings_have_the_same_drive_exactly_when_they_are_alike_or_half_a_turn_apart_so_a_common_drive_does_not_show_a_common_start
import Definitions.Def_APFSEO_ARuleRunOnBothRingsAndWhatIsThenPaid
import Definitions.Def_APFSEO_TheRuleThatCrossesTheDriveTwiceMoreInEachTurn
import Definitions.Def_APFSEO_EightChangesFromTwoOppositeStarts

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

theorem two_rules :
    exchange (together CompletionStudy.tick) ∧ exchange (together detour) ∧
    (∀ a, allowed a (CompletionStudy.tick a)) ∧ (∀ a, allowed a (detour a)) ∧
    clean CompletionStudy.tick ∧ ¬ clean detour :=
  ⟨fun _ => rfl,fun _ => rfl,tick_allowed,local_detour,
   rotation_clean (fun _ _ _ => rfl),fun h => (interrupted z0 (by decide)).2 (h _ (by decide))⟩

/-- The comparison is across two experiments. Prefixes of arbitrary
    length have zero additional support by live. -/
theorem prices (p : paid C hr x w s) (n : ℕ) :
    (settledBill C hr x w s CompletionStudy.tick n ↔ n%5 = 0) ∧
    (settledBill C hr x w s detour n ↔ n%7 = 0) := by
  have a : held (bank s.2 0) := p.2.2.1.2.2 0
  have b : held (bank s.2 1) := p.2.2.1.2.2 1
  rw [boundary _ p,boundary _ p,every_fifth _ a,every_fifth _ b,
    every_seventh _ a,every_seventh _ b,and_self,and_self]
  exact ⟨Iff.rfl,Iff.rfl⟩

/-- The entire admission profile sees the number of completed turns
    modulo four. This includes all spent-prefix suffix checks. -/
theorem compare_turns (p : paid C hr x w s) (i j : ℕ) :
    Future C x (wordAt w CompletionStudy.tick (5*i)) x (wordAt w detour (7*j)) ↔
      i%4 = j%4 := by
  have a : held (bank s.2 0) := p.2.2.1.2.2 0
  have b : held (bank s.2 1) := p.2.2.1.2.2 1
  rw [compare_at _ _ p,(complete_cycles _ a i).1,(complete_cycles _ b i).1,
    all_turns _ a j,all_turns _ b j,Prod.mk.injEq,
    SharedOrigin.exactly_mod _ a,SharedOrigin.exactly_mod _ b,and_self]

theorem raw_action (p : paid C hr x w s) (n : ℕ) :
    raw (roomAt s detour (7*n)).2 = ReentryStudy.advance^[n] (raw s.2) ∧
    RawRotation.relative (raw (roomAt s detour (7*n)).2) = RawRotation.relative (raw s.2) := by
  have a : held (bank s.2 0) := p.2.2.1.2.2 0
  have b : held (bank s.2 1) := p.2.2.1.2.2 1
  have g := (lifted detour p (7*n)).2
  rw [all_turns _ a n,all_turns _ b n] at g
  have u : bank (roomAt s detour (7*n)).2 0 = knock^[n] (bank s.2 0) := congrArg Prod.fst g
  have v : bank (roomAt s detour (7*n)).2 1 = knock^[n] (bank s.2 1) := congrArg Prod.snd g
  have eq : raw (roomAt s detour (7*n)).2 = raw (actW s (repeatWire (5*n))).2 := by
    rw [← pair_reads,← pair_reads (actW s (repeatWire (5*n))).2,u,v,
      runs_locally p,runs_locally p,(complete_cycles _ a n).1,(complete_cycles _ b n).1]
  rw [eq]
  exact (returned p n).2

theorem drive_exact (p : paid C hr x w s) (f : St → St) (m : ℕ) :
    (driveTest C x (wordAt w f m) ↔ (f^[m] (bank s.2 0)).1 = true) ∧
    charge ((wordAt w f m).append (cellTest90 0)) = keys ∧
    ∀ ε, bill86 ε ((wordAt w f m).append (cellTest90 0)) = 3*ε := by
  obtain ⟨d,r⟩ := Balance365.probe (live f p m).2.2 0
  have u : bank (roomAt s f m).2 0 = f^[m] (bank s.2 0) :=
    congrArg Prod.fst (lifted f p m).2
  change driveTest C x (wordAt w f m) ↔ (bank (roomAt s f m).2 0).1 = true at d
  rw [u] at d
  exact ⟨d,r⟩

/-- After the first gate change all sixteen gates match, even though
    the positive drive test has opposite admission. -/
theorem internal_read (p : paid C hr x w s) :
    (∀ i : Fin 2, (bank (roomAt s CompletionStudy.tick 2).2 i).2 =
      (bank (roomAt s detour 3).2 i).2) ∧
    (driveTest C x (wordAt w CompletionStudy.tick 2) ↔ ¬driveTest C x (wordAt w detour 3)) := by
  have a : held (bank s.2 0) := p.2.2.1.2.2 0
  have b : held (bank s.2 1) := p.2.2.1.2.2 1
  have g := (lifted CompletionStudy.tick p 2).2
  have h := (lifted detour p 3).2
  constructor
  · intro i
    fin_cases i
    · exact (congrArg (fun q : St × St => q.1.2) g).trans
        ((same_gates _ a 3).symm.trans (congrArg (fun q : St × St => q.1.2) h).symm)
    · exact (congrArg (fun q : St × St => q.2.2) g).trans
        ((same_gates _ b 3).symm.trans (congrArg (fun q : St × St => q.2.2) h).symm)
  · rw [(drive_exact p _ _).1,(drive_exact p detour 3).1,steps _ a 1 (by decide),
      at_station _ a 3 (by decide)]
    change (! (bank s.2 0).1) = true ↔ ¬ (! (!(bank s.2 0).1)) = true
    simp

end RawOrbit
