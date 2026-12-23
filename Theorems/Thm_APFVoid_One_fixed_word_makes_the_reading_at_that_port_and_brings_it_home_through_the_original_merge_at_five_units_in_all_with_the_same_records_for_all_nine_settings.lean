/-
name: APFVoid_One_fixed_word_makes_the_reading_at_that_port_and_brings_it_home_through_the_original_merge_at_five_units_in_all_with_the_same_records_for_all_nine_settings
title: One fixed word makes the reading at that port and brings it home through the original merge at five units in all, with the same records for all nine settings
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 036, two local sign controls on one 096 flight (Closet void/member-local-units-096), 23 December 2026, 13:46. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. inlet, atHome, delivered, execution: the column made at the port, and eight times it at home.
 2. wholeBill, sameBook: five units, and the same book.
 3. rawControl: without the reference the headings do not add.
note: It is of one prepared family. It gives neither of the two family laws that P10 asks. P10 is not derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AMakingAtThePortAndTheMergeAfterIt
import Theorems.Thm_APFVoid_At_one_fixed_port_the_second_heading_against_the_first_gives_the_sum_of_the_two_settings_and_at_four_units_in_all_five_questions_tell_the_five_totals_apart
import Definitions.Def_APFVoid_ThePortAndItsTwoHeadingsAfterEachNumberOfLaps

set_option autoImplicit false

noncomputable section

namespace Astra.LocalDeliver096

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open TwoWaysGrid (JField onlyAtJ zeroJ madeSecondF)

open TwoWays (Joint2 gainSecond)

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Lineage091 (move91)

open TicksBeforePair (site)

open LocalKernel096 (atPort)

open UnitSeats096 (Seat val index)

open EmissionMultiplicity (W source kept)

open LocalFlights096 (chosen level)

open LocalReceiver096 (laps carrier coeff sample res sig imag)

open FourPortMerge (merge takeCol)

private theorem makeAt (F : JField) (q : V3) (j : Joint2) (h : onRowOnly F)
    (value : gainSecond true (F site q)=j) : madeSecondF q true F=onlyAtJ site q j := by
  funext p v; by_cases e : p=site
  · subst p; by_cases w : v=q
    · subst v; simpa [madeSecondF,onlyAtJ] using value
    · simp [madeSecondF,onlyAtJ,w]
  · by_cases w : v=q
    · subst v; simp [madeSecondF,onlyAtJ,e,h p e q]; rfl
    · simp [madeSecondF,onlyAtJ,w]

private theorem ticks {F : JField} (h : onRowOnly F) : onRowOnly (RouteRim096.secondLap F) := by
  have step {G : JField} (k : Fin 3) (g : onRowOnly G) : onRowOnly (TwoWaysGrid.tickSecond k G) := by
    intro p e q; simp [TwoWaysGrid.tickSecond,MarkGrid.tickField,MarkWorld.relay,g p e,zeroJ]
  exact step 0 (step 2 (step 1 h))

private theorem only (q : V3) (j : Joint2) : onRowOnly (onlyAtJ site q j) := by
  intro p e r; simp [onlyAtJ,e]

private theorem initialRow (n : Nat) : onRowOnly (EmissionMultiplicity.state n).1.2 := by
  induction n with
  | zero =>
    change onRowOnly (CornerScalar.field _ (onlyAtJ site site TwoWays.singlet))
    rw [←CornerScalar.localized]; exact only _ _
  | succ n ih => exact ticks ih

theorem inlet (k : Fin 5) : (deposit k).1.2 = onlyAtJ site atPort (column k) := by
  exact makeAt _ _ _ (initialRow _) (congrArg (gainSecond true) (LocalReceiver096.nativeValue k))

private theorem four (s : Room) : (move91^[4] s).1.2=RouteRim096.secondLap^[4] s.1.2 := rfl

theorem atHome (k : Fin 5) : gainSecond true ((move91^[4] (deposit k)).1.2 site site) = out k := by
  rw [four,inlet]; fin_cases k <;> decide +kernel

theorem delivered (k : Fin 5) : (endRoom k).1.2=onlyAtJ site site (out k) := by
  apply makeAt _ _ _ _ (atHome k)
  rw [four,inlet]; exact ticks (ticks (ticks (ticks (only _ _))))

private theorem ready (q : V3) (s : Room) (j : Joint2) (val : gainSecond true (s.1.2 site q)=j)
    (nz : j.1.r≠0 ∨ j.1.x≠0) : runs (.grid _ (.mk (0,0) false q true) : Fr gTwo gTwo) s := by
  refine ⟨site,Or.inl ?_⟩
  rcases nz with r|x
  · exact Or.inl (show (s.1.2 site q).1.r≠0 from (congrArg (fun t : Joint2 => t.1.r) val).symm ▸ r)
  · exact Or.inr (show (s.1.2 site q).1.x≠0 from (congrArg (fun t : Joint2 => t.1.x) val).symm ▸ x)

theorem execution (k : Fin 5) : Executes step handoff (carrier k) (endRoom k) := by
  have p := ready _ _ _ (congrArg (gainSecond true) (LocalReceiver096.nativeValue k))
  have h := ready _ _ _ (atHome k)
  have openP : runs pick (carrier k) := p (by fin_cases k <;> decide)
  have openH : runs takeCol (move91^[4] (deposit k)) := h (by fin_cases k <;> decide)
  exact (executes_append step _ _ _ _).mpr ⟨deposit k,⟨_,⟨openP,rfl⟩,rfl⟩,(executes_append step _ _ _ _).mpr
    ⟨_,(HeldPortFlight.flight 4 _).1,_,⟨openH,rfl⟩,rfl⟩⟩

theorem wholeBill (a b : Seat) (C : NNReal) :
    InClass C gTwo source ⟨_,(chosen a b).append handoff⟩ ↔ 5≤cap C gTwo := by
  have fee : (keys ∪ charge handoff).card=5 := by
    rw [handoff,merge,charge_append,charge_append,(HeldPortFlight.flight 4 kept).2,Finset.empty_union,
      show keys=resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
    decide +kernel
  rw [LocalFlights096.future,LocalReceiver096.sameLaps,fee]
  exact ⟨And.right,fun paid => ⟨⟨_,execution _⟩,paid⟩⟩

theorem sameBook (k j : Fin 5) : (endRoom k).1.1=(endRoom j).1.1 ∧ (endRoom k).2=(endRoom j).2 := by
  have h (i : Fin 5) := EmissionMultiplicity.flightBook (laps i)
  change Function.update (Function.update (carrier k).1.1 _ true) _ true =
    Function.update (Function.update (carrier j).1.1 _ true) _ true ∧ (carrier k).2=(carrier j).2
  unfold carrier; rw [(h k).1,(h j).1,(h k).2,(h j).2]; exact ⟨rfl,rfl⟩

/-- The unnormalized fields at the fixed port fail the additive rectangle. -/
theorem rawControl :
    res (sample 0) + res (sample 2) ≠ res (sample 1) + res (sample 1) := by decide +kernel

end Astra.LocalDeliver096
