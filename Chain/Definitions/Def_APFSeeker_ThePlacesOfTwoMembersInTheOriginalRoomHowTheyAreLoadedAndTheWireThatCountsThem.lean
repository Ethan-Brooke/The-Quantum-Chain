/-
name: APFSeeker_ThePlacesOfTwoMembersInTheOriginalRoomHowTheyAreLoadedAndTheWireThatCountsThem
title: The places of two members in the original room, how they are loaded, and the wire that counts them
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 376, what a completed family keeps of its members (Closet seeker/376), 23 December 2026, 16:12. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: Data, port, Lead, addr, keyOf, inUse, board, tap, read, unpacked, load, placed, combine. Each bank sees one member.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TwoMembersBundledAsOneAtLeastAndBothAtEachPlace
import Definitions.Def_APFSeeker_TheReadingsThatACompletedRowCertifies
import Theorems.Thm_APFSeeker_To_count_the_marks_of_two_members_at_each_place_one_at_least_and_both_keeps_of_the_two_just_their_total
import Theorems.Thm_APFSeeker_On_one_original_service_two_preparations_a_quarter_turn_apart_give_two_different_certified_readings_and_the_very_same_paid_futures_at_the_end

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

abbrev Data := Outs 2 × Outs 2

abbrev port := Fin 2 × Bool

abbrev Lead := Wire twoModulators.dims

def addr (b : Bool) (i : port) : Fin 18 :=
  ⟨(if b then 9 else 0) + 1 + 2*i.1.val + i.2.toNat, by
    obtain ⟨r,t⟩ := i
    cases t <;> cases b <;> simp <;> omega⟩

def keyOf (j : Fin 18) : port :=
  (if j.val % 9 ≤ 2 then 0 else 1, decide (j.val % 2 = (if j.val < 9 then 0 else 1)))

abbrev inUse (j : Fin 18) : Prop := 1 ≤ j.val % 9 ∧ j.val % 9 ≤ 4

def board (f : Bool → port → Expr) : Lead :=
  (fun _ => .cross .blank, fun j => if inUse j then f (decide (9 ≤ j.val)) (keyOf j) else .blank)

def tap (b : Bool) (i : port) : Expr := .var (2+(addr b i).val)

def read (s : Room) (b : Bool) (i : port) := value (s.2.2 (addr b i))

def unpacked (s : Room) : Data := (read s false, read s true)

/-- Independent preparations. Neither input bank sees the other. -/
def load (p : Data) : Lead :=
  board fun b i => literal (if b then p.2 i else p.1 i)

def placed (p : Data) := acted (load p) kept

def combine : Lead :=
  board fun b i => if b then .cross (.beside (.cross (tap false i)) (.cross (tap true i)))
    else .beside (tap false i) (tap true i)

end Seeker.Delivery376
