/-
name: APFVoid_After_the_contact_a_knock_of_the_first_bank_leaves_the_stored_ring_where_it_stands_and_a_knock_of_the_second_moves_it_one_step_on
title: After the contact a knock of the first bank leaves the stored ring where it stands and a knock of the second moves it one step on
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 040, each member meets each partner once on 096 (Closet void/encounters-096), 23 December 2026, 15:00. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 stored: at every room and for every pair.
note: So the ring stored in that run is not shown to be both ones, and on these two knocks it is the second only. P10 is not claimed derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFVoid_After_the_contact_the_second_bank_stands_at_the_sum_of_the_two_stands_and_one_and_one_knock_of_it_is_an_advance_of_either
import Theorems.Thm_APFVoid_Each_member_can_be_brought_up_once_by_its_own_knocks_while_the_other_bank_keeps_the_places_before_it_and_after_the_fourth_the_whole_line_stands_in_the_room
import Definitions.Def_APFVoid_TheStandOfTheSecondBankAfterTheContact
import Definitions.Def_APFVoid_BringingUpOnePlaceAndSavingThoseBeforeIt

set_option autoImplicit false

noncomputable section

namespace Astra.Owner096

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge)

open Seeker.Dispatch (Room keys)

open Seeker.Domain089 (context89)

open Seeker.Prepare150 (atPhase)

open Seeker.Knock132 (after nativeWord)

open TwoInputs096 (Pair joined)

open SharedGate096 (phase actual)

/-- Before contact either input can be advanced. At the stored bank after
    contact two literal original knocks no longer act the same. -/
theorem stored (s : Room) (p : Pair) :
    let t := joined s p
    (∀ i, Executes step (nativeWord i) t (after i t) ∧ charge (nativeWord i) ⊆ keys) ∧
    context89 (after 0 t).2 1=context89 t.2 1 ∧
    atPhase 1 (after 1 t) (phase p+1) ∧
    ¬atPhase 1 (after 0 t) (phase p+1) := by
  intro t
  have h : atPhase 1 t (phase p) := actual s p
  have k := Seeker.Frame194.keepOther t 1 0 (by decide)
  refine ⟨fun i => ⟨Seeker.Knock132.nativeRuns _ _,by
    have a := Seeker.Prepare150.cost i 1
    change charge ((Seeker.Prepare150.knocks i 0).append (nativeWord i)) ⊆ keys at a
    rw [OccupiedFlight.charge_append] at a
    exact (Finset.union_subset_iff.mp a).2⟩,k,
    Seeker.Prepare150.advance _ _ _ h,?_⟩
  · intro q
    have old : atPhase 1 (after 0 t) (phase p) := k.trans h
    have ne (x : Fin 4) : Seeker.Interface149.input x ≠ Seeker.Interface149.input (x+1) := by
      fin_cases x <;> decide +kernel
    exact ne _ (congrArg Prod.fst (old.symm.trans q))

end Astra.Owner096
