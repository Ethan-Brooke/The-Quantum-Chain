/-
name: APFSeeker_A_second_fixed_wire_of_the_same_form_keeps_the_total_and_one_thing_more_whether_some_member_carried_both_first_marks
title: A second fixed wire of the same form keeps the total and one thing more, whether some member carried both first marks
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 376, what a completed family keeps of its members (Closet seeker/376), 23 December 2026, 16:12. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 andGate, bitGate, plain, atPort, additional, packed, pin, completeBits.
note: So a wire need not lose which marks came together. P11 is not claimed derived and stays counted. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheWireThatKeepsOneThingMore
import Theorems.Thm_APFSeeker_One_fixed_wire_of_the_original_room_takes_the_marks_of_two_members_that_are_loaded_there_to_one_at_least_and_both_at_each_place
import Definitions.Def_APFSeeker_ThePlacesOfTwoMembersInTheOriginalRoomHowTheyAreLoadedAndTheWireThatCountsThem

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

open Seeker.Raw376

open PortGate093 (flag)

theorem andGate (a b : Expr) (s : Room) :
    flag (conjunction a b) s = (flag a s && flag b s) := by
  change (!( (!flag a s) || (!flag b s))) = _
  cases flag a s <;> cases flag b s <;> rfl

theorem bitGate (s : Room) : flag extra s = bit (unpacked s) := by
  change (flag (conjunction _ _) s || flag (conjunction _ _) s) = _
  rw [andGate,andGate,look,look,look,look]
  rfl

theorem plain : wire false = combine := by rfl

theorem atPort (d : Bool) (p : Data) :
    unpacked (delivered d p) = bundle p.1 p.2 := by
  have h : unpacked (delivered d p) = unpacked (acted combine (placed p)) := by
    apply Prod.ext <;> funext i <;> obtain ⟨r,b⟩ := i <;>
      fin_cases r <;> cases b <;> cases d <;> rfl
  rw [h,forward,entered]

theorem additional (d : Bool) (p : Data) :
    value ((delivered d p).2.2 (17 : Fin 18)) = (d && bit p) := by
  cases d
  · rfl
  · change flag extra (placed p) = bit p
    rw [bitGate,entered]

theorem packed (d : Bool) (p : Data) (j : Fin 18)
    (h : j ≠ 17) (q : ¬ inUse j) : value ((delivered d p).2.2 j) = false := by
  change flag ((wire d).2 j) (placed p) = false
  have z : j.val ≠ 17 := fun e => h (Fin.ext e)
  simp only [wire,combine,board,z,decide_false,Bool.and_false,Bool.false_eq_true,if_false,if_neg q]
  rfl

theorem pin (j : Fin 18) (h : inUse j) :
    addr (decide (9 ≤ j.val)) (keyOf j) = j := by
  fin_cases j <;> first | rfl | exact absurd h (by decide)

theorem completeBits (d : Bool) (p q : Data) :
    (∀ j : Fin 18, value ((delivered d p).2.2 j) = value ((delivered d q).2.2 j)) ↔
      together p = together q ∧ (d && bit p) = (d && bit q) := by
  constructor
  · intro e
    have a : unpacked (delivered d p) = unpacked (delivered d q) :=
      Prod.ext (funext fun i => e (addr false i)) (funext fun i => e (addr true i))
    rw [atPort,atPort] at a
    exact ⟨(loss _ _ _ _).mp a,(additional d p).symm.trans ((e 17).trans (additional d q))⟩
  · rintro ⟨h,b⟩ j
    have a : unpacked (delivered d p) = unpacked (delivered d q) := by
      rw [atPort,atPort]
      exact (loss _ _ _ _).mpr h
    by_cases last : j = 17
    · rw [last,additional,additional,b]
    by_cases used : inUse j
    · have atCell (k : Bool) (i : port) :
          read (delivered d p) k i = read (delivered d q) k i := by
        cases k
        · exact congrFun (congrArg Prod.fst a) i
        · exact congrFun (congrArg Prod.snd a) i
      have r := atCell (decide (9 ≤ j.val)) (keyOf j)
      unfold read at r
      rwa [pin j used] at r
    · rw [packed d p j last used,packed d q j last used]

end Seeker.Delivery376
