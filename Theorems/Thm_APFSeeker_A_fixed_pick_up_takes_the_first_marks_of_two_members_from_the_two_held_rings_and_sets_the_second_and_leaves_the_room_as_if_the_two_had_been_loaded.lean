/-
name: APFSeeker_A_fixed_pick_up_takes_the_first_marks_of_two_members_from_the_two_held_rings_and_sets_the_second_and_leaves_the_room_as_if_the_two_had_been_loaded
title: A fixed pick up takes the first marks of two members from the two held rings and sets the second, and leaves the room as if the two had been loaded
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 376, what a completed family keeps of its members (Closet seeker/376), 23 December 2026, 16:12. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 fromEight, taken, collected, firstHeld.
note: P11 is not claimed derived and stays counted. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheWordThatPicksTheFirstMarksUpFromTheTwoHeldRings
import Theorems.Thm_APFSeeker_From_the_original_source_two_rings_can_be_held_each_at_any_of_its_four_phases_at_three_records_with_the_whole_task_kept
import Definitions.Def_APFSeeker_ThePhasesOfTheFirstMarksOfTwoMembersAndTheWordThatHoldsTwoRingsThere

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

open Seeker.Interface149 (eight)

open Seeker.Trial150 (Complete)

open PortGate093 (literal)

open APFMark.Inside (drawCell)

theorem fromEight (f : Bool → Bool) (b : Bool) :
    eight (phaseOf f) (if b then 7 else 3) = f b := by
  cases b <;> unfold phaseOf <;> cases f false <;> cases f true <;> rfl

theorem taken (p : Data) (b t : Bool) :
    drawCell twoModulators.dims (started p).2 (gate b t) =
      drawCell twoModulators.dims kept.2 (literal (bits p b (0,t))) := by
  have e : eight (first p b) (if t then 7 else 3) = bits p b (0,t) :=
    fromEight (fun j => bits p b (0,j)) t
  rw [← e]
  cases b <;> cases t <;> rfl

theorem collected (p : Data) :
    acted (pickup (second p)) (started p) = placed p := by
  apply Prod.ext
  · rfl
  apply Prod.ext
  · rfl
  funext j
  have e (b : Bool) (i : port) :
      drawCell twoModulators.dims (started p).2
        (if i.1 = 0 then gate b i.2 else literal (second p b i.2)) =
      drawCell twoModulators.dims kept.2 (literal (bits p b i)) := by
    obtain ⟨r,t⟩ := i
    fin_cases r
    · exact taken p b t
    · change drawCell twoModulators.dims (started p).2 (literal (second p b t)) =
        drawCell twoModulators.dims kept.2 (literal (second p b t))
      cases second p b t <;> rfl
  change drawCell twoModulators.dims (started p).2 ((pickup (second p)).2 j) =
    drawCell twoModulators.dims kept.2 ((load p).2 j)
  simp only [pickup,load,board]
  split
  · exact e _ _
  · rfl

theorem firstHeld (B : NNReal) (hc : 1 ≤ B) (hr : Respects B) (p : Data) :
    Complete B hr false (inbound p) (placed p) := by
  have e := extend hc (fromSource B hc hr p).1 (pickup (second p)) (fun _ => rfl)
  rw [collected] at e
  exact e

end Seeker.Delivery376
