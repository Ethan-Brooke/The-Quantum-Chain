/-
name: APFSeeker_On_two_present_signs_a_making_at_home_runs_at_six_units_exactly_when_they_agree_and_the_reread_of_one_port_at_five_units_exactly_when_they_are_opposed
title: On two present signs a making at home runs at six units exactly when they agree, and the reread of one port at five units exactly when they are opposed
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 371 (Closet seeker/371), 23 December 2026, 13:47. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. zero, responses, through, successful: the whole task is kept to the end.
 2. flat: with rereads only, agreement too costs five units.
note: P11 stays counted. Each answer is a trial of its own, and no word chooses between them. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TwoPresentSignsAndTheTwoQuestionsOfThem
import Theorems.Thm_APFSeeker_The_nine_deliveries_of_035_keep_the_registered_trial_and_its_whole_task_and_if_a_seat_may_be_empty_no_function_of_the_room_and_its_records_gives_the_product_of_the_two

set_option autoImplicit false

noncomputable section

namespace Seeker.Link371

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open OccupiedFlight (charge charge_append)

open TicksBeforePair (site)

open Astra

open EmissionMultiplicity (W source kept)

open Seeker.Dispatch (Room keys)

open UnitSeats096 (Seat index)

open UnitInlet096 (selected readPort)

open UnitReturn096 (fees twice)

open UnitTests096 (ask)

open Seeker.Return (satisfies)

theorem zero (x y : Bool) : total x y = 2 ↔ x ≠ y := by
  cases x <;> cases y <;> decide

theorem responses (C : NNReal) (x y b : Bool) :
    InClass C gTwo source ⟨_,test x y b⟩ ↔
    b = decide (x = y) ∧ (if b then 6 else 5 : NNReal) ≤ cap C gTwo := by
  cases b
  · change InClass C gTwo source ⟨_,(selected (seat x) (seat y)).append (readPort 2)⟩ ↔ _
    rw [UnitInlet096.reread]
    cases x <;> cases y <;> simp [seat,index,Fin.ext_iff]
  · change InClass C gTwo source ⟨_,(selected (seat x) (seat y)).append (ask 2)⟩ ↔ _
    rw [UnitTests096.paid]
    cases x <;> cases y <;> simp [seat,index,Fin.ext_iff]

private theorem oldPrice (j : Fin 5) : (fees j ∪ charge (readPort j)).card = 5 := by
  unfold fees
  rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
  fin_cases j <;> decide +kernel

theorem through (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (x y : Bool)
    (u : W) (live : InClass C gTwo source ⟨_,(startPair x y).append u⟩)
    (same : ∀ z, Executes step u (twice (total x y)) z → z.2 = (twice (total x y)).2) :
    ∃ z, Executes step ((startPair x y).append u) source z ∧ satisfies C hr z ∧
      ∀ {g : Ctx} (v : Word Fr gTwo g),
      InClass C gTwo source ⟨_,((startPair x y).append u).append v⟩ ↔
        (∃ t, Executes step v z t) ∧
        ((charge ((startPair x y).append u) ∪ charge v).card:NNReal) ≤ cap C gTwo := by
  obtain ⟨go,_,_,_,met⟩ := delivered C hc hr (seat x) (seat y)
  obtain ⟨z,tail⟩ := ((later C go u).mp live).1
  have run : Executes step ((startPair x y).append u) source z :=
    (executes_append step _ _ _ _).mpr ⟨_,go,tail⟩
  exact ⟨_,run,extend u tail met (same z tail),fun v => later C run v⟩

theorem successful (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (x y b : Bool)
    (live : InClass C gTwo source ⟨_,test x y b⟩) :
    (charge (test x y b)).card = (if b then 6 else 5) ∧
    ∃ z, Executes step (test x y b) source z ∧ satisfies C hr z ∧
      ∀ {g : Ctx} (v : Word Fr gTwo g),
        InClass C gTwo source ⟨_,(test x y b).append v⟩ ↔
        (∃ t, Executes step v z t) ∧
        ((charge (test x y b) ∪ charge v).card:NNReal) ≤ cap C gTwo := by
  constructor
  · rw [test,charge_append,startPair,UnitInlet096.selected,UnitInlet096.price]
    cases b
    · have no := ((responses C x y false).mp live).1
      have e : index (seat x) (seat y) = 2 := (zero x y).mpr (by intro q; simp [q] at no)
      rw [e]; exact oldPrice _
    · exact UnitTests096.testPrice 2 (index (seat x) (seat y))
  · apply through C hc hr x y (probe b) live
    intro z go
    cases b <;> obtain ⟨m,⟨_,rfl⟩,rfl⟩ := go <;> rfl

/-- An alternative family asking only for already written ports. -/
theorem flat (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (x y : Bool)
    (h : 5 ≤ cap C gTwo) :
    (∀ j, InClass C gTwo source ⟨_,(startPair x y).append (readPort j)⟩ ↔ total x y = j) ∧
    ((total x y ≠ 2) ↔ x = y) ∧
    (charge ((startPair x y).append (readPort (total x y)))).card = 5 ∧
    ∃ z, Executes step ((startPair x y).append (readPort (total x y))) source z ∧
      satisfies C hr z ∧ ∀ {g : Ctx} (v : Word Fr gTwo g),
      InClass C gTwo source ⟨_,((startPair x y).append (readPort (total x y))).append v⟩ ↔
        (∃ t, Executes step v z t) ∧
        ((charge ((startPair x y).append (readPort (total x y))) ∪ charge v).card:NNReal)
          ≤ cap C gTwo := by
  have all (j : Fin 5) :
      InClass C gTwo source ⟨_,(startPair x y).append (readPort j)⟩ ↔ total x y = j :=
    (UnitInlet096.reread (seat x) (seat y) j C).trans (and_iff_left h)
  refine ⟨all,by simp [zero],?_,through C hc hr x y _ ((all _).mpr rfl) ?_⟩
  · rw [charge_append,startPair,UnitInlet096.selected,UnitInlet096.price]
    exact oldPrice _
  · rintro z ⟨m,⟨_,rfl⟩,rfl⟩; rfl

end Seeker.Link371
