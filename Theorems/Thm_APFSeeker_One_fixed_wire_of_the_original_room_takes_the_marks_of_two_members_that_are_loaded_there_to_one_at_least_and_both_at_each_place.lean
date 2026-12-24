/-
name: APFSeeker_One_fixed_wire_of_the_original_room_takes_the_marks_of_two_members_that_are_loaded_there_to_one_at_least_and_both_at_each_place
title: One fixed wire of the original room takes the marks of two members that are loaded there to one at least and both at each place
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 376, what a completed family keeps of its members (Closet seeker/376), 23 December 2026, 16:12. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 look, cells, entered, forward.
note: P11 is not claimed derived and stays counted. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_ThePlacesOfTwoMembersInTheOriginalRoomHowTheyAreLoadedAndTheWireThatCountsThem
import Theorems.Thm_APFSeeker_To_count_the_marks_of_two_members_at_each_place_one_at_least_and_both_keeps_of_the_two_just_their_total
import Theorems.Thm_APFSeeker_On_one_original_service_two_preparations_a_quarter_turn_apart_give_two_different_certified_readings_and_the_very_same_paid_futures_at_the_end
import Definitions.Def_APFSeeker_TwoMembersBundledAsOneAtLeastAndBothAtEachPlace
import Definitions.Def_APFSeeker_TheReadingsThatACompletedRowCertifies

set_option autoImplicit false

noncomputable section

namespace Seeker.Delivery376

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open OccupiedFlight (charge charge_append)

open TicksBeforePair (site)

open Astra

open EmissionMultiplicity (W source kept)

open Seeker.Dispatch (Room keys)

open APFMark.Inside (Wire twoModulators)

open HeldPortGate (applyWire acted resetWire initial)

open LawsOfForm

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach

open Seeker.Raw376

open PortGate093 (literal flag)

theorem look (s : Room) (b : Bool) (i : port) : flag (tap b i) s = read s b i := by
  obtain ⟨r,t⟩ := i
  fin_cases r <;> cases t <;> cases b <;> rfl

theorem cells (f : Bool → port → Expr) (s : Room) (b : Bool) (i : port) :
    read (acted (board f) s) b i = flag (f b i) s := by
  obtain ⟨r,t⟩ := i
  fin_cases r <;> cases t <;> cases b <;> rfl

theorem entered (p : Data) : unpacked (placed p) = p := by
  apply Prod.ext <;> funext i
  · change read (acted (board _) kept) false i = _
    rw [cells]
    change flag (literal (p.1 i)) kept = _
    cases p.1 i <;> rfl
  · change read (acted (board _) kept) true i = _
    rw [cells]
    change flag (literal (p.2 i)) kept = _
    cases p.2 i <;> rfl

theorem forward (s : Room) :
    unpacked (acted combine s) = bundle (unpacked s).1 (unpacked s).2 := by
  apply Prod.ext <;> funext i
  · change read (acted (board _) s) false i = _
    rw [cells]
    change (flag (tap false i) s || flag (tap true i) s) = _
    rw [look,look]; rfl
  · change read (acted (board _) s) true i = _
    rw [cells]
    change (!( (!flag (tap false i) s) || (!flag (tap true i) s))) = _
    rw [look,look]
    change _ = (read s false i && read s true i)
    cases read s false i <;> cases read s true i <;> rfl

end Seeker.Delivery376
