/-
name: APFSeeker_On_the_original_service_the_first_sign_is_loaded_alone_its_partner_is_brought_up_after_it_and_of_the_two_offered_answers_just_the_right_one_runs
title: On the original service the first sign is loaded alone, its partner is brought up after it, and of the two offered answers just the right one runs
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 374 (Closet seeker/374), 23 December 2026, 15:05. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 supply, atGate, prepared, respond, cheap, feesInside: at the original keys.
note: P11 stays counted.  The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheFirstSignLoadedAloneAndThePartnerBroughtUpAfter
import Theorems.Thm_APFSeeker_The_guard_the_paid_futures_and_the_field_give_one_and_the_same_bit_and_with_it_the_ordered_reading_is_the_only_one_that_fits_at_every_precision
import Definitions.Def_APFSeeker_TheComparisonOf370FromAnySourceOfTheBit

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

open Seeker.Link371 (seat)

open APFMark.Inside (Wire twoModulators)

open HeldPortGate (applyWire acted resetWire initial held settingWire setting)

open LawsOfForm

theorem supply (x y : Bool) :
    acted (partner y) (held x false) = held x y := by
  cases x <;> cases y <;> apply Prod.ext <;> first | rfl | (apply Prod.ext <;> funext j <;> fin_cases j <;> rfl)

theorem atGate (x y b : Bool) :
    value ((acted (matchWire b) (held x y)).2.1 0) = true ↔ b = decide (x = y) := by
  cases x <;> cases y <;> cases b <;> decide +kernel

theorem prepared (x : Bool) :
    Executes step (launch x) kept (held x false) :=
  (executes_append step _ _ _ _).mpr
    ⟨initial,⟨_,⟨trivial,rfl⟩,rfl⟩,(HeldPortGate.prepared x false).1⟩

theorem respond (x y b : Bool) (z : Room) :
    Executes step (finish y b) (held x false) z ↔ b = decide (x = y) ∧ z = kept := by
  let u := acted (matchWire b) (held x y)
  have one : step _ _ (Fr.marks (0,0) (.wire twoModulators (partner y)))
      (held x false) (held x y) := ⟨trivial,(supply x y).symm⟩
  have two : step _ _ (Fr.marks (0,0) (.wire twoModulators (matchWire b)))
      (held x y) u := ⟨trivial,rfl⟩
  have back : Executes step HeldRoute096.clean u kept := HeldRoute096.cleanRun u
  have hit (e : b = decide (x = y)) : Executes step (finish y b) (held x false) kept :=
    ⟨_,one,_,two,_,⟨(atGate x y b).mpr e,rfl⟩,back⟩
  constructor
  · intro go
    have e : b = decide (x = y) := by
      obtain ⟨r,⟨_,er⟩,t,⟨_,et⟩,_,⟨v,_⟩,_⟩ := go
      have a : r = held x y := er.trans (supply x y)
      rw [a] at et
      apply (atGate x y b).mp
      rw [et] at v
      exact v
    exact ⟨e,(Seeker.Pair083.reached83 _ go).symm.trans (Seeker.Pair083.reached83 _ (hit e))⟩
  · rintro ⟨e,rfl⟩
    exact hit e

theorem cheap (w : Wire twoModulators.dims) : charge (applyWire w) ⊆ keys := by
  change keptFrag _ _ _ (.marks (0,0) (.wire twoModulators w)) ∪ ∅ ⊆ keys
  rw [Finset.union_empty]
  exact Seeker.Dispatch.wireCost w

theorem feesInside (x y b : Bool) : charge ((launch x).append (finish y b)) ⊆ keys := by
  have cl : charge HeldRoute096.clean ⊆ keys := by
    change keptFrag _ _ _ (.marks (0,0) (.wire twoModulators _)) ∪ ∅ ⊆ keys
    rw [Finset.union_empty]
    exact Seeker.Dispatch.wireCost _
  rw [charge_append,launch,charge_append]
  apply Finset.union_subset (Finset.union_subset (cheap resetWire) (cheap (settingWire x false)))
  change _ ∪ (_ ∪ ((∅ : Finset (Fin 2)).map (inrE gTwo) ∪ charge HeldRoute096.clean)) ⊆ keys
  refine Finset.union_subset (Seeker.Dispatch.wireCost (partner y))
    (Finset.union_subset (Seeker.Dispatch.wireCost (matchWire b)) (Finset.union_subset ?_ cl))
  intro v h
  obtain ⟨i,hi,_⟩ := Finset.mem_map.mp h
  exact (Finset.notMem_empty i hi).elim

end Seeker.Guard374
