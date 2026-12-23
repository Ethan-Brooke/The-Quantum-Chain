/-
name: APFVoid_with_the_three_service_keys_and_two_lane_contacts_any_spatial_records_keep_the_bill_at_five_just_when_they_are_among_the_five
title: With the three service keys and two lane contacts, any spatial records keep the bill at five just when they are among the five
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. The union with any set of spatial addresses has five members exactly when that set is contained in the five.
note: Counts of addresses in one ledger. The inlet is mounted from outside: its spatial connections are assumed, and an old native word cannot supply them (FiveTrials093). A conditional apparatus, not a new input. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFVoid_two_lane_records_kept_by_native_makes_and_the_three_original_keys_are_five_and_the_service_follows
import Definitions.Def_APFVoid_FourLanesWithTheirOwnBooksWhatTheyKeepAndTheLedgerWithTheOriginalKeys

set_option autoImplicit false

namespace Astra.SpatialBill093

open APFOne.OccupiedFlight (charge)

open Seeker.Dispatch (keys)

open InletRecords093 (LedgerKey ledger)

/-- Any spatial records are counted by their actual addresses in the same
    ledger. Repeated visits to either lane contact or any service key count once. -/
theorem exactFive (w : Seeker.Trial150.LocalWord) (paid : charge w ⊆ keys)
    (spatial : Finset LedgerKey) :
    ((ledger w ∪ spatial).card = 5 ↔ spatial ⊆ ledger w) ∧
    (¬ spatial ⊆ ledger w → 6 ≤ (ledger w ∪ spatial).card) := by
  classical
  have five := (InletRecords093.five w paid).1
  have subset : ledger w ⊆ ledger w ∪ spatial := Finset.subset_union_left
  have fresh (h : ¬ spatial ⊆ ledger w) : (ledger w).card < (ledger w ∪ spatial).card := by
    apply Finset.card_lt_card
    exact Finset.ssubset_iff_subset_ne.mpr ⟨subset,fun e => h (by rw [e]; exact Finset.subset_union_right)⟩
  constructor
  · constructor
    · intro h; by_contra miss; have := fresh miss; omega
    · intro h; rwa [Finset.union_eq_left.mpr h]
  · intro h; have := fresh h; omega

end Astra.SpatialBill093
