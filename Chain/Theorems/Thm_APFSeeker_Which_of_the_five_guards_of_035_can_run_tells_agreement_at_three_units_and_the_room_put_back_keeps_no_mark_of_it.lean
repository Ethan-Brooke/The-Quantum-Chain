/-
name: APFSeeker_Which_of_the_five_guards_of_035_can_run_tells_agreement_at_three_units_and_the_room_put_back_keeps_no_mark_of_it
title: Which of the five guards of 035 can run tells agreement at three units, and the room put back keeps no mark of it
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 371 (Closet seeker/371), 23 December 2026, 13:47. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 firstPrice, entryAdmission, active_iff, restored: the guard, its bill and the room after.
note: P11 stays counted. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_AgreementToldByWhichGuardRuns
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

open UnitSeats096 (entry entryIff entryFee)

open scoped Classical

variable (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)

include hc hr

theorem firstPrice : (keys.card : NNReal) ≤ cap C gTwo ∧ keys.card = 3 := by
  have pay := (Seeker.Derivation.originalRun C hc hr false Seeker.Pair083.named83).2.1.2
  rw [(Seeker.Derivation.exactTask C hr).2.1] at pay
  exact ⟨pay,by
    rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
    decide +kernel⟩

theorem entryAdmission (a b : Seat) (k : Fin 5) :
    InClass C gTwo source ⟨_,entry a b k⟩ ↔ k = index a b := by
  change (_ ∧ ((charge _).card:NNReal) ≤ _) ↔ _
  rw [entryFee,and_iff_left (firstPrice C hc hr).1]
  exact ⟨fun ⟨_,go⟩ => ((entryIff _ _ _ _).mp go).1,
    fun eq => ⟨_,(entryIff _ _ _ _).mpr ⟨eq,rfl⟩⟩⟩

theorem active_iff (a b : Seat) :
    active C a b ↔ index a b ≠ 2 := by
  simp only [active,entryAdmission C hc hr]
  exact ⟨by rintro ⟨_,d,rfl⟩; exact d,fun d => ⟨_,d,rfl⟩⟩

theorem restored (a b : Seat) :
    let w := entry a b (index a b)
    InClass C gTwo source ⟨_,w⟩ ∧ Executes step w source kept ∧
    Seeker.Return.satisfies C hr kept ∧ charge w = keys ∧ (charge w).card = 3 ∧
    ∀ {g : Ctx} (v : Word Fr gTwo g),
      InClass C gTwo source ⟨_,w.append v⟩ ↔ (∃ t, Executes step v kept t) ∧
      ((keys ∪ charge v).card:NNReal) ≤ cap C gTwo := by
  have go := (entryIff a b (index a b) kept).mpr ⟨rfl,rfl⟩
  have met := (Seeker.Derivation.originalRun C hc hr false Seeker.Pair083.named83).2.2.2.2.2.1
  refine ⟨(entryAdmission C hc hr _ _ _).mpr rfl,go,met,entryFee _ _ _,?_,?_⟩
  · rw [entryFee,(firstPrice C hc hr).2]
  · intro g v
    rw [later C go,entryFee]

end Seeker.Link371
