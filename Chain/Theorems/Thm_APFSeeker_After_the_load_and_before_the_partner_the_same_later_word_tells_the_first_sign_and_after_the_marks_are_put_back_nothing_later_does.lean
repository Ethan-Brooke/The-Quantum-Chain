/-
name: APFSeeker_After_the_load_and_before_the_partner_the_same_later_word_tells_the_first_sign_and_after_the_marks_are_put_back_nothing_later_does
title: After the load and before the partner the same later word tells the first sign, and after the marks are put back nothing later does
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 374 (Closet seeker/374), 23 December 2026, 15:05. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 live, cleared: at the cut, and at the end.
note: P11 stays counted.  The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_A_row_of_such_offers_on_one_service_runs_exactly_when_every_answer_offered_is_right_and_leaves_the_full_room_and_every_paid_future_as_they_were_at_three_units
import Definitions.Def_APFSeeker_ARowOfOffersOnOneOriginalService
import Mathlib.Data.Real.Basic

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

open HeldPortGate (held resetWire settingWire)

variable (B : NNReal) (hc : 1 ≤ B) (hr : Respects B)

include hc hr

theorem live (l : List Check) (ok : valid l) (x : Bool) :
    let w := (trial l).append (launch x)
    Executes step w source (held x false) ∧
    InClass B gTwo source ⟨_,w⟩ ∧ charge w = keys ∧
    (∀ y b, InClass B gTwo source ⟨_,w.append (finish y b)⟩ ↔ b = decide (x = y)) := by
  intro w
  have h := intact B hc hr l ok
  have run : Executes step w source (held x false) :=
    (executes_append _ _ _ _ _).mpr ⟨kept,h.1,prepared x⟩
  have low : charge (launch x) ⊆ keys := by
    rw [launch,charge_append]
    exact Finset.union_subset (cheap resetWire) (cheap (settingWire x false))
  have e : charge w = keys := by
    unfold w
    rw [charge_append,h.2.2.2.1,Finset.union_eq_left.mpr low]
  have budget := (Seeker.Link371.firstPrice B hc hr).1
  have yes : InClass B gTwo source ⟨_,w⟩ := by
    refine ⟨⟨_,run⟩,?_⟩
    change ((charge w).card:NNReal) ≤ _
    rwa [e]
  refine ⟨run,yes,e,fun y b => ?_⟩
  have cheapEnd : charge (finish y b) ⊆ keys := by
    have sub := feesInside x y b
    rw [charge_append] at sub
    exact Finset.Subset.trans Finset.subset_union_right sub
  rw [Seeker.Link371.later B run,e,Finset.union_eq_left.mpr cheapEnd,and_iff_left budget]
  exact ⟨fun ⟨z,hz⟩ => ((respond _ _ _ _).mp hz).1,
    fun eq => ⟨kept,(respond _ _ _ _).mpr ⟨eq,rfl⟩⟩⟩

/-- Same physical suffix sees the stored sign at the live cut, then all completed
    transcripts coalesce, including the cost of any further experiment. -/
theorem cleared (l k : List Check) (hl : valid l) (hk : valid k) {g : Ctx} (v : Word Fr gTwo g) :
    InClass B gTwo source ⟨_,(trial l).append v⟩ ↔
      InClass B gTwo source ⟨_,(trial k).append v⟩ :=
  ((intact B hc hr l hl).2.2.2.2.2 v).trans ((intact B hc hr k hk).2.2.2.2.2 v).symm

end Seeker.Guard374
