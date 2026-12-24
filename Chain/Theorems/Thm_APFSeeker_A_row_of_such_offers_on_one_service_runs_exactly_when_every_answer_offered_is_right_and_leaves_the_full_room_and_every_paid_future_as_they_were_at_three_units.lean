/-
name: APFSeeker_A_row_of_such_offers_on_one_service_runs_exactly_when_every_answer_offered_is_right_and_leaves_the_full_room_and_every_paid_future_as_they_were_at_three_units
title: A row of such offers on one service runs exactly when every answer offered is right, and leaves the full room and every paid future as they were at three units
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 374 (Closet seeker/374), 23 December 2026, 15:05. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 returns, small, bound, intact: of any finite length.
note: P11 stays counted. The answers are offered and not found.  The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_ARowOfOffersOnOneOriginalService
import Theorems.Thm_APFSeeker_On_the_original_service_the_first_sign_is_loaded_alone_its_partner_is_brought_up_after_it_and_of_the_two_offered_answers_just_the_right_one_runs
import Definitions.Def_APFSeeker_TheFirstSignLoadedAloneAndThePartnerBroughtUpAfter

set_option autoImplicit false

noncomputable section

namespace Seeker.Guard374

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

theorem returns (l : List Check) (z : Room) :
    Executes step (session l) kept z ↔ valid l ∧ z = kept := by
  induction l with
  | nil => simp [session,Executes,valid,eq_comm]
  | cons t l ih =>
    obtain ⟨x,y,b⟩ := t
    rw [session,executes_append]
    have align : valid ((x,y,b)::l) ↔ b = decide (x=y) ∧ valid l := by simp [valid]
    rw [align]
    constructor
    · rintro ⟨v,left,right⟩
      obtain ⟨u,hx,hy⟩ := (executes_append _ _ _ _ _).mp left
      have eq := (Seeker.Pair083.reached83 _ hx).symm.trans (Seeker.Pair083.reached83 _ (prepared x))
      rw [eq] at hy
      obtain ⟨e,rfl⟩ := (respond _ _ _ _).mp hy
      exact ⟨⟨e,(ih.mp right).1⟩,(ih.mp right).2⟩
    · rintro ⟨⟨e,good⟩,rfl⟩
      exact ⟨kept,(executes_append _ _ _ _ _).mpr
        ⟨_,prepared x,(respond _ _ _ _).mpr ⟨e,rfl⟩⟩,ih.mpr ⟨good,rfl⟩⟩

theorem small (l : List Check) : charge (session l) ⊆ keys := by
  induction l with
  | nil => exact Finset.empty_subset _
  | cons t l ih =>
    obtain ⟨x,y,b⟩ := t
    rw [session,charge_append]
    exact Finset.union_subset (feesInside x y b) ih

variable (B : NNReal) (hc : 1 ≤ B) (hr : Respects B)

include hc hr

theorem bound (l : List Check) :
    charge (trial l) = keys ∧
    (∀ z, Executes step (trial l) source z ↔ valid l ∧ z = kept) ∧
    (InClass B gTwo source ⟨_,trial l⟩ ↔ valid l) := by
  have old := Seeker.Link371.registered B hc hr
  have orig : charge Seeker.Coupling.trial = keys :=
    (Seeker.Derivation.exactTask B hr).2.1
  have fee : charge (trial l) = keys := by
    rw [trial,charge_append,orig,Finset.union_eq_left.mpr (small l)]
  have go (z : Room) : Executes step (trial l) source z ↔ valid l ∧ z = kept := by
    rw [trial,executes_append]
    constructor
    · rintro ⟨v,h,t⟩
      have eq := (Seeker.Pair083.reached83 _ h).symm.trans (Seeker.Pair083.reached83 _ old.2.2.2.1)
      rw [eq] at t
      exact (returns _ _).mp t
    · intro h
      exact ⟨_,old.2.2.2.1,(returns _ _).mpr h⟩
  refine ⟨fee,go,?_⟩
  change ((_ : Prop) ∧ ((charge (trial l)).card : NNReal) ≤ cap B gTwo) ↔ _
  rw [fee,and_iff_left (Seeker.Link371.firstPrice B hc hr).1]
  exact ⟨fun ⟨z,h⟩ => ((go z).mp h).1,fun h => ⟨kept,(go kept).mpr ⟨h,rfl⟩⟩⟩

theorem intact (l : List Check) (ok : valid l) :
    Executes step (trial l) source kept ∧ InClass B gTwo source ⟨_,trial l⟩ ∧
    Seeker.Return.satisfies B hr kept ∧
    charge (trial l) = keys ∧ (charge (trial l)).card = 3 ∧
    ∀ {g : Ctx} (v : Word Fr gTwo g),
      InClass B gTwo source ⟨_,(trial l).append v⟩ ↔ (∃ t, Executes step v kept t) ∧
      ((keys ∪ charge v).card:NNReal) ≤ cap B gTwo := by
  obtain ⟨fee,exec,paid⟩ := bound B hc hr l
  have go := (exec kept).mpr ⟨ok,rfl⟩
  have met := (Seeker.Derivation.originalRun B hc hr false Seeker.Pair083.named83).2.2.2.2.2.1
  refine ⟨go,paid.mpr ok,met,fee,?_,?_⟩
  · rw [fee,(Seeker.Link371.firstPrice B hc hr).2]
  · intro g v
    rw [Seeker.Link371.later B go,fee]

end Seeker.Guard374
