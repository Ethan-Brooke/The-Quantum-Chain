/-
name: APFVoid_each_headings_path_runs_as_a_paid_word_from_the_original_start_and_keeps_thirteen_addresses_sixteen_with_the_service
title: Each heading's path runs as a paid word from the original start, and keeps thirteen addresses, sixteen with the service
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. From the 093 start with any memory, each heading's word runs, carries its own column to the second port, and keeps the marks.
 2. It keeps thirteen addresses; with the three service keys, sixteen.
note: The price of these two histories, and no least price. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_EachHeadingsPathAsAGridWordFromTheOriginalStart
import Theorems.Thm_APFVoid_two_grid_words_of_twelve_hops_one_for_each_heading_added_carry_the_whole_joint_from_one_port_to_the_other
import Definitions.Def_APFVoid_TheTwelveHopPathOfEachHeadingBetweenTheTwoPortsAndTheirSumAsAFieldMap

set_option autoImplicit false

namespace Astra.WordBranches093

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open TwoWaysGrid (JField zeroJ onlyAtJ)

open APFOne.TicksBeforePair (site)

open Seeker.Ports093 (port93)

open TiedHops APFSib.MobiusOccupant.JointRuns

open WordTransport093 (headings branch)

open PortFlight093 (seed)

theorem firstMake (h : Bool) :
    TwoWaysGrid.madeSecondF (port93 false) h seed = onlyAtJ site (port93 false) (selected h) := by
  funext p q
  by_cases hp : p=site
  · subst p; simp [TwoWaysGrid.madeSecondF,onlyAtJ,selected]
  · have empty := PortDelivery093.noHiddenPacket p (port93 false) (by simp [hp])
    cases h <;> simp [TwoWaysGrid.madeSecondF,onlyAtJ,hp,empty,TwoWays.gainSecond,MarkWorld.partOn,zeroJ]

theorem openSteps (h : Bool) : AllOpenJ (selected h) (steps false h) := by
  cases h <;> simp only [steps,headings,List.map_cons,List.map_nil,AllOpenJ] <;> decide +kernel

theorem arrived (h : Bool) :
    jointReach (jointRunOf gTwo.1 (steps false h)) (site,port93 false) = (site,port93 true) ∧
    jointCarried (jointRunOf gTwo.1 (steps false h)) (selected h) = selected h := by
  cases h <;> decide +kernel

/-- Both outward legs run separately from the very same full input. Each
    final room carries just its own selected column, and keeps the marks. -/
theorem executesLeg (h : Bool) (m : Seeker.Contact.Memory) :
    ∃ z, Executes step (original false h) (PortDelivery093.start m) z ∧
      z.2 = m ∧ z.1.2 = onlyAtJ site (port93 true) (selected h) := by
  let X := (PortDelivery093.start m).1
  let u := TiedGrid.act (selectPort false h) X
  have enabled : TiedGrid.runs (selectPort false h) X := by
    change ∃ p, TwoWays.secondOpen h (seed p (port93 false))
    exact ⟨site,by cases h <;> unfold TwoWays.secondOpen MarkWorld.SideOpen <;> decide +kernel⟩
  have cut : u.2 = onlyAtJ site (port93 false) (selected h) := firstMake h
  obtain ⟨v,go,last⟩ := a_run_of_hops_of_both_ways_with_every_side_open_leaves_one_joint_where_the_run_reaches
    (steps false h) gTwo.1 (site,port93 false) (selected h) u cut (openSteps h)
  have whole : Executes TiedGrid.step (gridWord false h) X v := ⟨u,⟨enabled,rfl⟩,go⟩
  refine ⟨(v,m),(a_grid_word_runs_in_the_one_world_exactly_as_alone gTwo.2 _ m X _).2 ⟨whole,rfl⟩,rfl,?_⟩
  simpa only [(arrived h).1,(arrived h).2] using last

theorem originalCost (d h : Bool) :
    (records d h).card = 13 ∧ (records d h ∪ Seeker.Dispatch.keys).card = 16 := by
  rw [records,original,a_carried_grid_word_keeps_what_it_keeps_alone,
    show Seeker.Dispatch.keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
  cases d <;> cases h <;> decide +kernel

end Astra.WordBranches093
