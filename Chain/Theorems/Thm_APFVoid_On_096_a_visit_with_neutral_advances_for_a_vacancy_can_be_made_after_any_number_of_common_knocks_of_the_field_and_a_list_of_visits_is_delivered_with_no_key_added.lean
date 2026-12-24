/-
name: APFVoid_On_096_a_visit_with_neutral_advances_for_a_vacancy_can_be_made_after_any_number_of_common_knocks_of_the_field_and_a_list_of_visits_is_delivered_with_no_key_added
title: On 096 a visit with neutral advances for a vacancy can be made after any number of common knocks of the field, and a list of visits is delivered with no key added
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 053, does the first return supply common positions on 096 (Closet void/position-096), 23 December 2026, 20:40. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 tagged, ordinary, fee, shifted, commutes, visit, run.
note: What a vacancy must advance is not derived, and oriented multiplicity is not taken of any record. No count changes. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_VisitsWithASetNumberOfNeutralAdvancesForAVacancyOnAFieldTurnedByTheCommonKnock
import Theorems.Thm_APFVoid_One_common_word_on_the_three_paid_keys_hides_every_difference_of_the_finished_histories_or_none_and_with_the_references_lined_up_the_signed_readings_are_the_whole_numbers
import Definitions.Def_APFVoid_TwoHistoriesThatAgreeOnceVacantVisitsHaveLinedTheirReferencesUp

set_option autoImplicit false

noncomputable section

namespace Astra.Flight053

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open APFOne.TurnWriter

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W kept)

open Divide047 (point)

open JointReading096 (Family grid finalRoom measured unit)

open JointFlight096 (Slot laps)

open LiveRounds096 (three four)

open NativeGuard096 (data)

open TwoInputs096 (Phase Pair lamp)

open Banks096 (onBoth held)

open SameStop096 (Ends)

open Line096 (arm waitFor)

open ContactRun096 (shift)

open Seeker.Lineage091 (move91)

open TwoWaysGrid (JField)

open RouteRim096 (firstLap secondLap)

theorem tagged (k : ℕ) (a : Slot) : (post k a).map arm=due k (arm a) := by
  cases a <;> simp [arm,post,due]

theorem ordinary (s : Room) (l : List Slot) :
    aligned s 0 l ↔ s.1=(finalRoom l).1 := by
  unfold aligned field
  rw [LapTests096.coordinates];rfl

theorem fee (bs : List (Option Bool)) : charge (path bs)=∅ := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [path,block,charge_append,charge_append,ih,(HeldPortFlight.flight _ kept).2,
      (UnitTests096.fly _ kept).2];simp

theorem shifted (n : ℕ) (s : Room) :
    (shift n s).1=(s.1.1,go n s.1.2) ∧ (shift n s).2=s.2 := by
  have k : (move91^[n] s)=((s.1.1,secondLap^[n] s.1.2),s.2) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
      rfl
  rw [shift,k]
  exact ⟨rfl,rfl⟩

theorem commutes (n m : ℕ) : Function.Commute (go n) (turnField^[m]) := by
  have a : Function.Commute firstLap turnField := fun f =>
    Seeker.Source242.moveTurn 3 0 (0,0) f
  have b : Function.Commute secondLap turnField := fun f =>
    Seeker.Source242.moveTurn 0 3 (0,0) f
  exact ((a.iterate_left 4).comp_left (b.iterate_left n)).iterate_right m

theorem visit (s : Room) {m : ℕ} {l : List Slot} (h : aligned s m l) (a : Slot) :
    ∃ t, Executes step (block (arm a)) s t ∧ t.2=s.2 ∧ aligned t m (a::l) := by
  let n := waitFor (arm a)
  refine ⟨shift n s,(executes_append step _ _ _ _).mpr ⟨_,(HeldPortFlight.flight n s).1,
    (UnitTests096.fly 4 (move91^[n] s)).1⟩,(shifted n s).2,?_⟩
  unfold aligned at *
  unfold field
  rw [(shifted n s).1,h,ContactRun096.newField,(shifted _ _).1]
  change (_,go n (turnField^[m] (finalRoom l).1.2))=(_,turnField^[m] (go (laps a) (finalRoom l).1.2))
  rw [commutes n m,show n=laps a from Line096.time a]

theorem run {s : Room} {m : ℕ} {l : List Slot} (h : aligned s m l) (z : List Slot) :
    ∃ t, Executes step (path (z.map arm)) s t ∧ t.2=s.2 ∧ aligned t m (z++l) := by
  induction z with
  | nil => exact ⟨s,rfl,rfl,h⟩
  | cons a z ih =>
    obtain ⟨v,g,i,j⟩ := ih
    obtain ⟨t,r,p,q⟩ := visit v j a
    exact ⟨t,(executes_append step _ _ _ _).mpr ⟨_,g,r⟩,p.trans i,q⟩

end Astra.Flight053
