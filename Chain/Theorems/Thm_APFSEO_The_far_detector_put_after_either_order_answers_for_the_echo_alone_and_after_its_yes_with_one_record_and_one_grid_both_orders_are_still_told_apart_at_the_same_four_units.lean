/-
name: APFSEO_The_far_detector_put_after_either_order_answers_for_the_echo_alone_and_after_its_yes_with_one_record_and_one_grid_both_orders_are_still_told_apart_at_the_same_four_units
title: The far detector put after either order answers for the echo alone, and after its yes, with one record and one grid, both orders are still told apart at the same four units
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Can a broken echo decide when the ring turns?" (Closet apf-seo/time-echo-timing-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. sees_echo, reaches: the answer, and that it leaves the marks alone.
 2. detector_charge, whole_charge: a whole bill of four, which the later gate question does not raise.
 3. run_trial: the trial runs and keeps the task.
 4. after_detector, both_at_four: the gate question after it.
note: So a record of the broken echo does not choose the order. On the original serving trial with a supplied table of links. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheFarDetectorAfterAnOrderAndTheRoomItLeaves
import Theorems.Thm_APFSEO_No_one_fixed_later_word_goes_through_exactly_when_the_order_of_the_ring_matches_the_echo_for_a_word_allowed_on_two_matched_settings_is_allowed_on_the_crossed_ones
import Theorems.Thm_APFSEO_On_two_nominated_tables_of_links_the_far_port_answers_exactly_when_the_echo_does_not_come_back_though_another_broken_echo_is_not_seen_there_at_any_budget
import Definitions.Def_APFSEO_WhetherALaterWordIsAllowedForATableAndAnOrder
import Definitions.Def_APFSEO_WhetherTheEchoComesBackAsItWent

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

open Seeker.Link226 (mk rd addr check cost bit)

open Seeker.Trial142 (flightRun flightCharge)

theorem sees_echo (hc : 1 ≤ C) (b : Bool) (k : Fin 2) (a o : Bool) :
    InClassQO C gTwo (launch (table a) b) ⟨gTwo,trial k o⟩ ↔
      ¬exactEcho (table a) ∧ 4 ≤ cap C gTwo := by
  have e := grid_blind hc b k detector rfl (table a) o
  have eq : (wholeWord k).append detector = Seeker.Link226.readAt k :=
    (Word.append_assoc (wholeWord k) (flight 6) check).symm
  rw [eq] at e
  exact e.trans (seen hc (respects hc) b k a)

theorem reaches (k : Fin 2) (o : Bool) :
    (atPort k o).1 = (arrive true k).1 ∧ (atPort k o).2 = (cut k o).2 := by
  exact ⟨Seeker.Link226.linkedSame (flight 6) (grid_fixed _ k o)
    (flightRun 6 _) (flightRun 6 _), (Seeker.Trial142.carried 6 _).2.1⟩

theorem detector_charge : charge detector = {addr} := by
  have e : charge detector = charge (flight 6) ∪ charge check := charge_append (flight 6) check
  rw [flightCharge,cost.1,Finset.empty_union] at e
  exact e

theorem whole_charge (hc : 1 ≤ C) (b : Bool) (k : Fin 2) (o : Bool) :
    charge (trial k o) = Seeker.Link226.paid ∧
    charge ((trial k o).append screen) = Seeker.Link226.paid ∧
    ∀ ε, bill86 ε (trial k o) = 4*ε ∧ bill86 ε ((trial k o).append screen) = 4*ε := by
  have ch : charge (trial k o) = Seeker.Link226.paid := by
    rw [trial,charge_append,detector_charge,
      (linked hc b k o (table true)).2.2.1,Finset.union_comm,Finset.singleton_union]
    rfl
  have sub : charge screen ⊆ Seeker.Link226.paid :=
    Finset.Subset.trans (cellTestKeys90 13) (Finset.subset_insert _ _)
  have afterRead : charge ((trial k o).append screen) = Seeker.Link226.paid := by
    rw [charge_append,ch,Finset.union_eq_left.mpr sub]
  refine ⟨ch,afterRead,?_⟩
  intro ε
  change ε * calibration gTwo (charge _) = _ ∧ ε * calibration gTwo (charge _) = _
  rw [ch,afterRead,cost.2.2,mul_comm]
  exact ⟨rfl,rfl⟩

theorem run_trial (hc : 1 ≤ C) (b : Bool) (k : Fin 2) (o : Bool) :
    Executes stepQO (trial k o) (launch (table true) b) (record k o) ∧
    (record k o).1.1.1 bit = true ∧
    Seeker.Return.satisfies C (respects hc) ((record k o).1.1,(record k o).2) ∧
    (record k o).1 = (finish true k).1 ∧ (record k o).2 = (cut k o).2 := by
  have src := linked hc b k o (table true)
  obtain ⟨a,m⟩ := reaches k o
  have g : runsQO mk (atPort k o) := by
    have ge := (Seeker.Link226.guard true k).mpr rfl
    change APFPaper6.TwoWaysGrid.openFirstAt Seeker.Link226.port false (atPort k o).1.1.2
    rw [a]; exact ge
  have pay := Seeker.Link226.saved C (respects hc) (cut k o) (atPort k o) src.2.2.2.2.1
    (Seeker.Trial142.carried 6 (liftRoom (table true) (cut k o))).1 m
  have r : Executes stepQO check (atPort k o) (record k o) :=
    (Seeker.Link226.readRun _ _).mpr ⟨g,rfl⟩
  have s : Executes stepQO check (arrive true k) (finish true k) :=
    (Seeker.Link226.readRun _ _).mpr ⟨(Seeker.Link226.guard true k).mpr rfl,rfl⟩
  have keep : ∀ z : StQ gTwo, (actQO mk z).2 = z.2 := fun _ => rfl
  have m1 : (record k o).2 = (cut k o).2 := (keep (atPort k o)).trans m
  refine ⟨?_,pay.1,pay.2.2.2,Seeker.Link226.linkedSame _ a r s,m1⟩
  exact (executes_append stepQO _ _ _ _).mpr
    ⟨_,src.1,(executes_append stepQO (flight 6) check _ _).mpr ⟨_,flightRun 6 _,r⟩⟩

/-- Even after the same positive link record, the paid gate read still
    distinguishes the two orders. -/
theorem after_detector (hc : 1 ≤ C) (b : Bool) (k : Fin 2) (o : Bool) :
    InClassQO C gTwo (launch (table true) b) ⟨gTwo,(trial k o).append screen⟩ ↔
      answer C (start site b named83) (order k o) ∧ 4 ≤ cap C gTwo := by
  have run := run_trial hc b k o
  have costAfter := (whole_charge hc b k o).2.1
  rw [charge_append] at costAfter
  rw [Seeker.Trial142.suffix C _ run.1,screen_run,run.2.2.2.2,costAfter,cost.2.2,
    (Blank362.reading ((both hc b k).1 o)).1]

theorem both_at_four (hc : 1 ≤ C) (fit : 4 ≤ cap C gTwo) (b : Bool) (k : Fin 2) :
    ¬exactEcho (table true) ∧
    (∀ o, InClassQO C gTwo (launch (table true) b) ⟨gTwo,trial k o⟩) ∧
    (record k false).1 = (record k true).1 ∧
    ¬ (InClassQO C gTwo (launch (table true) b) ⟨gTwo,(trial k false).append screen⟩ ↔
       InClassQO C gTwo (launch (table true) b) ⟨gTwo,(trial k true).append screen⟩) := by
  refine ⟨reachable_breaks,fun o => (sees_echo hc b k true o).mpr ⟨reachable_breaks,fit⟩,
    (run_trial hc b k false).2.2.2.1.trans (run_trial hc b k true).2.2.2.1.symm,?_⟩
  rw [after_detector hc b k false,after_detector hc b k true,and_iff_left fit,and_iff_left fit]
  exact (both hc b k).2

end EchoTiming
