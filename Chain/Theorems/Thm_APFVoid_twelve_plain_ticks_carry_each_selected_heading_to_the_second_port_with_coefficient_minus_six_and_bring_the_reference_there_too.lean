/-
name: APFVoid_twelve_plain_ticks_carry_each_selected_heading_to_the_second_port_with_coefficient_minus_six_and_bring_the_reference_there_too
title: Twelve plain ticks carry each selected heading to the second port with coefficient -6, and bring the reference there too
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. The twelve ticks are the sum over 4,096 paths. The two selected ones are among them, each with coefficient one.
 2. Over all paths each selected column arrives with coefficient -6, and the reference spreads into the second port.
 3. So the second port is neither the wanted joint nor its reverse, and the home joint is changed.
note: The 093 trial as supplied: its fields, its joint grammar and its original service. A calibrated instrument, and no input is replaced. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheTwelveTickFlightOfTheOnePacketStartAndTheTwoSelectedColumns
import Theorems.Thm_APFVoid_the_signed_fields_are_the_start_with_the_two_executed_end_fields_added_or_taken_away

set_option autoImplicit false

set_option cbv.warning false

namespace Astra.RecombinedFlight093

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open TicksBeforePair (site)

open TwoWaysGrid (JField zeroJ onlyAtJ)

open TwoWays (Joint2)

open Seeker.Ports093 (port93)

open Seeker.Contact (Memory)

open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

open PortFlight093 (flight rightAt seed signal)

open PortDelivery093 (start)

open WordBranches093 (selected steps)

open TiedHops APFSib.MobiusOccupant.JointRuns

theorem commonClock (F : JField) : jointTicks axes F = flight 4 F := rfl

/-- Sib's expansion of the actual twelve ticks is over all 4096 histories
    on each supplied summand. The two previously selected terms occur in it. -/
theorem allPaths (F : JField) :
    flight 4 F = ((jointRunsAlong axes).map (fun r => jointRunField r F)).sum :=
  (commonClock F) ▸ the_joint_field_after_ticks_is_the_sum_over_runs_of_both_ways axes F

theorem count : (jointRunsAlong axes).length = 4096 := by
  decide +kernel

theorem included (h : Bool) :
    jointRunOf gTwo.1 (steps false h) ∈ jointRunsAlong axes := by
  have mem (s : List (Bool × Bool)) (c : TiedGrid.Ctx) :
      jointRunOf c s ∈ jointRunsAlong (jointAxesFrom c (s.map Prod.fst)) := by
    induction s generalizing c with
    | nil => simp [jointRunOf,jointRunsAlong,jointAxesFrom]
    | cons pair rest ih =>
      obtain ⟨w,b⟩ := pair
      simp only [List.map_cons,jointAxesFrom,jointRunsAlong,List.mem_append,List.mem_map]
      cases b
      · exact Or.inr ⟨_,ih (nextCtx w c),rfl⟩
      · exact Or.inl ⟨_,ih (nextCtx w c),rfl⟩
  have same : (steps false h).map Prod.fst = List.replicate 12 false := by cases h <;> rfl
  simpa only [same,axes] using mem (steps false h) gTwo.1

theorem oneTerm (h : Bool) :
    jointRunField (jointRunOf gTwo.1 (steps false h)) (onlyAtJ site L (selected h)) =
      onlyAtJ site Q (selected h) := by
  rw [a_joint_run_carries_a_joint_at_one_pair_of_places_to_the_pair_it_reaches _ site L _,
    (WordBranches093.arrived h).1,(WordBranches093.arrived h).2]

/-- Inputs used to read the two parts of a single unmeasured shot. -/
theorem portAccounting :
    tagged = (⟨0,0,4,0⟩,⟨-4,0,0,0⟩) ∧ rightAt 4 signal = times (-6) tagged ∧
    rightAt 4 signal = TwoWays.jadd tagged (times (-7) tagged) := by
  rw [PortFlight093.signalPort]
  decide +kernel

theorem columnPort (h : Bool) :
    rightAt 4 (onlyAtJ site L (selected h)) = times (-6) (selected h) := by
  cases h <;> decide_cbv

theorem referenceFlight :
    flight 4 R site site = times 4 FixedReference093.home ∧
    rightAt 4 R = (⟨8,-4,8,4⟩,⟨-8,4,-8,-4⟩) := by decide_cbv

theorem actualPort :
    rightAt 4 seed = TwoWays.jadd (rightAt 4 R) (times (-6) tagged) ∧
    rightAt 4 seed ≠ tagged ∧ rightAt 4 seed ≠ times (-1) tagged := by
  rw [PortFlight093.delayedPort,referenceFlight.2]
  decide +kernel

theorem actualHome : flight 4 seed site site = (⟨4,16,36,0⟩,⟨-36,0,-4,16⟩) := by decide_cbv

theorem oneFlight (m : Memory) :
    Executes step (laps101 4) (start m) (cut m) ∧ OccupiedFlight.charge (laps101 4) = ∅ ∧
    (cut m).1.2 site site ≠ FixedReference093.home ∧
    (cut m).1.2 site Q ≠ tagged ∧ (cut m).1.2 site Q ≠ times (-1) tagged := by
  refine ⟨lapRun101 _ _,lapCharge101 _,?_,actualPort.2⟩
  change flight 4 seed site site ≠ _
  rw [actualHome]
  decide +kernel

end Astra.RecombinedFlight093
