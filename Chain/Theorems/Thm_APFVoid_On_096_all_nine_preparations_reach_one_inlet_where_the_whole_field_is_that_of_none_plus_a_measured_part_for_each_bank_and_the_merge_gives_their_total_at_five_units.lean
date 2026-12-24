/-
name: APFVoid_On_096_all_nine_preparations_reach_one_inlet_where_the_whole_field_is_that_of_none_plus_a_measured_part_for_each_bank_and_the_merge_gives_their_total_at_five_units
title: On 096 all nine preparations reach one inlet where the whole field is that of none plus a measured part for each bank, and the merge gives their total at five units
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 035, one ring calibrates the two-ring sum (Closet void/one-ring-unit-096), 23 December 2026, 13:17; research, carried under record 196. Definitions are placed apart from theorems, and raised limits are taken out. No statement
 is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. weight, enters, exits, price, billed: one offer runs on each.
 2. measured, output, independentFields: at this later inlet the field is a sum of parts.
 3. future, reread, allTests: with room for five, two preparations have the same paid futures exactly when their totals agree.
note: The port is still chosen by a question of the two together. It is an identity of nine reached fields, and not the general input. P10 is not derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. The general input of oriented multiplicity is not derived. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheWholeWordOfEachOfTheNinePreparationsAndTheFieldAtTheInlet
import Theorems.Thm_APFVoid_On_096_one_packet_by_one_of_five_ports_comes_home_as_sixteen_times_a_total_from_minus_two_to_two_beside_one_reference_and_through_the_original_merge_as_sixty_four_times_it
import Theorems.Thm_APFVoid_On_096_each_of_two_banks_can_be_absent_or_minus_or_plus_and_of_five_fixed_offers_exactly_the_one_that_fits_their_total_runs_with_no_record_of_either
import Definitions.Def_APFVoid_FivePortsWithTheirLapsOutAndBack
import Definitions.Def_APFVoid_NinePreparationsOfTwoBanksAndFiveOffersThatAskOfBoth

set_option autoImplicit false

noncomputable section

namespace Astra.UnitInlet096

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open OccupiedFlight (charge charge_append)

open TicksBeforePair (site)

open TwoWaysGrid (JField onlyAtJ)

open WriterBoundary (addField)

open EmissionMultiplicity (W kept source)

open Seeker.Dispatch (Room keys)

open UnitSeats096 (Seat index val entry)

open UnitReturn096 (port fees inlet final circuit returned twice)

open FourPortMerge (merge)

theorem weight (a b : Seat) : UnitReturn096.value (index a b)=val a + val b := by
  simp [UnitReturn096.value,index,val]; omega

theorem enters (a b : Seat) (k : Fin 5) (u : Room) :
    Executes step (arrive a b k) source u ↔ k=index a b ∧ u=returned k := by
  constructor
  · intro go
    obtain ⟨s,pre,tail⟩ := (executes_append step _ _ _ _).mp go
    obtain ⟨yes,rfl⟩ := (UnitSeats096.entryIff _ _ _ _).mp pre
    exact ⟨yes,(Seeker.Pair083.reached83 _ tail).symm.trans (Seeker.Pair083.reached83 _ (UnitReturn096.run k).1)⟩
  · rintro ⟨yes,rfl⟩
    exact (executes_append step _ _ _ _).mpr ⟨_,(UnitSeats096.entryIff _ _ _ _).mpr ⟨yes,rfl⟩,(UnitReturn096.run k).1⟩

theorem exits (a b : Seat) (k : Fin 5) (u : Room) :
    Executes step (trial a b k) source u ↔ k=index a b ∧ u=twice k := by
  constructor
  · intro go
    obtain ⟨s,pre,tail⟩ := (executes_append step _ _ _ _).mp go
    obtain ⟨yes,rfl⟩ := (enters _ _ _ _).mp pre
    exact ⟨yes,(Seeker.Pair083.reached83 _ tail).symm.trans (Seeker.Pair083.reached83 _ (UnitReturn096.run k).2)⟩
  · rintro ⟨yes,rfl⟩
    exact (executes_append step _ _ _ _).mpr ⟨_,(enters _ _ _ _).mpr ⟨yes,rfl⟩,(UnitReturn096.run k).2⟩

theorem price (a b : Seat) (k : Fin 5) : charge (trial a b k)=fees k := by
  rw [trial,arrive,charge_append,charge_append,UnitSeats096.entryFee,Finset.union_assoc]
  simpa only [charge_append] using (UnitReturn096.prices k).1

theorem billed (a b : Seat) (k : Fin 5) (C : NNReal) :
    InClass C gTwo source ⟨_,trial a b k⟩ ↔ k=index a b ∧ 5 ≤ cap C gTwo := by
  change (_ ∧ ((charge _).card:NNReal) ≤ _) ↔ _
  rw [price,(UnitReturn096.prices k).2]
  constructor
  · rintro ⟨⟨_,go⟩,paid⟩; exact ⟨((exits _ _ _ _).mp go).1,paid⟩
  · rintro ⟨yes,paid⟩; exact ⟨⟨_,(exits _ _ _ _).mpr ⟨yes,rfl⟩⟩,paid⟩

theorem measured (a b : Seat) : field a b = onlyAtJ site site (inlet (val a + val b)) := by
  rw [field,UnitReturn096.backField,weight]

theorem output (a b : Seat) :
    (twice (index a b)).1.2 = onlyAtJ site site (final (val a + val b)) := by
  rw [UnitReturn096.lastField,weight]

theorem independentFields (a b : Seat) :
    addField (field a b) (field 1 1) = addField (field a 1) (field 1 b) := by
  simp only [measured]
  funext p q
  by_cases here : p=site ∧ q=site
  · simp only [addField,onlyAtJ,if_pos here]
    apply Prod.ext <;> apply Num4.ext <;> simp [inlet,TwoWays.jadd,nadd,val]
    all_goals ring
  · simp [addField,onlyAtJ,here]

theorem future (a b : Seat) {g : Ctx} (u : Word Fr gTwo g) (C : NNReal) :
    InClass C gTwo source ⟨_,(selected a b).append u⟩ ↔
      (∃ y, Executes step u (twice (index a b)) y) ∧
      ((fees (index a b) ∪ charge u).card:NNReal) ≤ cap C gTwo := by
  change (_ ∧ ((charge _).card:NNReal) ≤ _) ↔ _
  rw [charge_append,selected,price]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨_,go⟩
    obtain ⟨s,pr,tail⟩ := (executes_append step _ _ _ _).mp go
    exact ⟨_,((exits _ _ _ _).mp pr).2 ▸ tail⟩
  · rintro ⟨_,go⟩
    exact ⟨_,(executes_append step _ _ _ _).mpr ⟨_,(exits _ _ _ _).mpr ⟨rfl,rfl⟩,go⟩⟩

theorem reread (a b : Seat) (j : Fin 5) (C : NNReal) :
    InClass C gTwo source ⟨_,(selected a b).append (readPort j)⟩ ↔ index a b=j ∧ 5 ≤ cap C gTwo := by
  have rd (k : Fin 5) : (∃ y, Executes step (readPort j) (twice k) y) ↔ k=j := by
    have bit : (twice k).1.1 (TiedGrid.wayRec false (0,0) (port j) true) = true ↔ k=j := by
      fin_cases k <;> fin_cases j <;> decide +kernel
    constructor
    · rintro ⟨_,_,⟨yes,_⟩,_⟩; exact bit.mp yes
    · intro eq; exact ⟨_,_,⟨bit.mpr eq,rfl⟩,rfl⟩
  have fee (k : Fin 5) : (fees k ∪ charge (readPort k)).card=5 := by
    unfold fees
    rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
    fin_cases k <;> decide +kernel
  rw [future,rd]; by_cases e : index a b=j
  · rw [← e,fee]; rfl
  · simp [e]

theorem allTests (a b c d : Seat) (C : NNReal) (ok : 5 ≤ cap C gTwo) :
    (∀ {g : Ctx} (u : Word Fr gTwo g),
      InClass C gTwo source ⟨_,(selected a b).append u⟩ ↔ InClass C gTwo source ⟨_,(selected c d).append u⟩) ↔
      val a + val b = val c + val d := by
  constructor
  · intro h
    have eq := h (readPort (index c d))
    rw [reread,reread] at eq
    rw [←weight,←weight,(eq.mpr ⟨rfl,ok⟩).1]
  · intro ok g u
    have same : index a b = index c d := by
      apply Fin.ext; simp [index,val] at *; omega
    rw [future,future,same]

end Astra.UnitInlet096
