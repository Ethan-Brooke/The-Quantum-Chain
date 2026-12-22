/-
name: APFVoid_a_native_test_of_two_back_contacts_passes_just_the_two_active_settings_and_its_complement_just_the_two_others
title: A native test of two back contacts passes just the two active settings, and its complement just the two others
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. The test runs exactly when the two contacts are equal, or, for the other test, unequal.
 2. It keeps the grid and all four back contacts, and uses addresses of the three service keys.
 3. On the active settings the lower heading after the two crossings is real.
note: The 093 trial as supplied: its fields, its joint grammar and its original service. A calibrated instrument, and no input is replaced. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_ANativeTestThatTwoBackContactsAreEqualAndItsComplement
import Theorems.Thm_APFVoid_one_calibration_from_any_memory_shows_the_second_ring_and_two_crossings_put_the_signed_coefficient_on_the_lower_heading
import Definitions.Def_APFVoid_TheSecondRingsDisplayAndTheTwoCrossingsOfIt

set_option autoImplicit false

namespace Astra.SecondFilter093

open APFPaper1.Continuation APFOne LawsOfForm

open APFMark.Inside (twoModulators Wire runWire signZ)

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Trial150 (LocalWord)

open Seeker.Contact (Memory)

open Seeker.Relay196 (backSigns)

open PortGate093 (flag)

open InletControl093 (setting)

open KeptSign093 (controlRoom settingWord)

open SecondDisplay093 (crossed signed display)

theorem bits (s : Room) : flag eqContacts s = ((backSigns s).r + (backSigns s).x != 0) :=
  (Seeker.Drive197.eqValue s _ _).trans (Seeker.Drive197.together _ _)

theorem enabled (s : Room) (a : Bool) :
    Executes step (test a) s (after a s) ↔
      (((backSigns s).r + (backSigns s).x != 0) = a) := by
  have guard : Executes step (test a) s (after a s) ↔ flag (ask a) s = true := by
    constructor
    · rintro ⟨_,⟨_,rfl⟩,_,⟨h,_⟩,_⟩; exact h
    · intro h; exact ⟨_,⟨trivial,rfl⟩,_,⟨h,rfl⟩,rfl⟩
  rw [guard,← bits]
  cases a
  · change (!flag eqContacts s) = true ↔ flag eqContacts s = false
    cases flag eqContacts s <;> decide
  · rfl

theorem carries (a : Bool) (s : Room) : (after a s).1 = s.1 ∧
    backSigns (after a s) = backSigns s := ⟨rfl,rfl⟩

theorem price (a : Bool) : charge (test a) ⊆ keys := by
  change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators (wire a))) ∪
    ((∅ : Finset (Fin 2)).map (inrE gTwo) ∪ ∅) ⊆ keys
  rw [Finset.union_empty]
  apply Finset.union_subset (Seeker.Dispatch.wireCost _)
  intro v hv; obtain ⟨i,hi,_⟩ := Finset.mem_map.mp hv; exact (Finset.notMem_empty i hi).elim

/-- This single bank checks the two back contacts on the original room. Active histories
    have an exactly real lower heading after the two crossings. -/
theorem selected (m : Memory) : ∃ n : Fin 4, ∀ (k : Fin 4) (a : Bool),
    let w := settingWord n k
    let s := controlRoom m n k
    (Executes step (w.append (test a)) (PortDelivery093.start m) (after a s) ↔
      decide (setting k ≠ .bypass) = a) ∧
    charge (w.append (test a)) ⊆ keys ∧
    backSigns (after a s) = display k ∧
    (setting k ≠ .bypass → (crossed (backSigns (after a s))).z = 0) := by
  obtain ⟨n,h⟩ := SecondDisplay093.calibration m
  refine ⟨n,?_⟩; intro k a w s
  obtain ⟨go,fee,_,raw⟩ := h k
  have transport := (carries a s).2.trans raw
  have table : ((display k).r + (display k).x != 0) = decide (setting k ≠ .bypass) := by
    fin_cases k <;> decide +kernel
  refine ⟨?_,?_,transport,?_⟩
  · have guard := enabled s a
    rw [show backSigns s = display k from raw,table] at guard
    constructor
    · intro all
      obtain ⟨y,pre,tail⟩ := (executes_append step _ _ _ _).mp all
      have eq := (Seeker.Pair083.reached83 _ pre).symm.trans (Seeker.Pair083.reached83 _ go)
      change y = s at eq
      rw [eq] at tail
      exact guard.mp tail
    · exact fun ok => (executes_append step _ _ _ _).mpr ⟨_,go,guard.mpr ok⟩
  · rw [charge_append]; exact Finset.union_subset fee (price a)
  · rw [transport,SecondDisplay093.fourPhases]; fin_cases k <;> decide +kernel

end Astra.SecondFilter093
