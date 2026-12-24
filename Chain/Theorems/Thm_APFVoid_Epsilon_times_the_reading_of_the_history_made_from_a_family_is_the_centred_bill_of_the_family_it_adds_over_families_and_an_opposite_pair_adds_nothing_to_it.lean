/-
name: APFVoid_Epsilon_times_the_reading_of_the_history_made_from_a_family_is_the_centred_bill_of_the_family_it_adds_over_families_and_an_opposite_pair_adds_nothing_to_it
title: Epsilon times the reading of the history made from a family is the centred bill of the family, it adds over families, and an opposite pair adds nothing to it
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 050, which distinctions survive the held family comparison on 096 (Closet void/held-096), 23 December 2026, 19:31. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 members, linked, side, opposite, restored, zeroes.
note: The list of visits is made from the held experiment and is not carried over by any one physical step. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_EpsilonTimesTheSignedReadingOfTheHistoryMadeFromAFamily
import Theorems.Thm_APFVoid_A_completed_reading_sent_ring_by_ring_to_contacts_of_096_two_marked_outputs_forward_two_unmarked_back_and_a_split_vacant_reads_as_its_marked_outputs_less_its_rings
import Theorems.Thm_APFSib_A_price_for_kept_records_that_is_read_by_oriented_multiplicity_and_that_no_hold_changes_is_one_charge_for_the_run_and_the_same_for_each_record_and_such_a_price_is_so_read
import Definitions.Def_APFVoid_ARingOfACompletedReadingAsOneContactOf096AndAListOfReadingsAsAHistory
import Definitions.Def_APFSib_WhatTwoReadingsKeepAlikeAPriceOnKeptRecordsAndThreeThingsSaidOfSuchAPrice

set_option autoImplicit false

noncomputable section

namespace Astra.Bill050

open APFPaper1.Continuation APFOne

open APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld APFSib.K1Experiments

open APFSib.K2Readout APFSib.K1OnNRings APFSib.K1FromTheTable

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K5OnTheOccupant

open Lone096 (Tap Tape cell done play val)

open Lone096.Tap

open Divide047 (point atEnd equal)

open Balance046 (together)

open Reading048 (sync signed cancellation)

open ReturnPass096 (blank)

open EmissionMultiplicity (source W)

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open JointReading096 (finalRoom)

open LiveRounds096 (three four)

variable {n : ℕ}

open APFSib.PriceOfARecord (a_merged_familys_reading_is_its_members_bills)

open Pair050 (line row width single join reversed)

/-- This proof computes a single member from the two outputs at each ring.
    The only addition along the tape is the decoded 096 concatenation law. -/
theorem members (eps : ℝ) (P : List (Outs n)) :
    read eps P = (P.map fun o => eps * ((marked o).card : ℝ) - eps * n).sum := by
  induction P with
  | nil => simp [read,line,Balance046.nilVal]
  | cons o P ih =>
    change eps * (val (row o ++ line P) : ℝ) = _
    rw [together,single,Int.cast_add,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,
      mul_add,mul_sub,List.map_cons,List.sum_cons]
    rw [←ih]; rfl

theorem linked (eps : ℝ) (P : List (Outs n)) :
    read eps P = familyReading eps P :=
  (members eps P).trans (a_merged_familys_reading_is_its_members_bills eps P).symm

theorem side (eps : ℝ) (P Q : List (Outs n)) :
    read eps (P++Q)=read eps P+read eps Q := by
  rw [read,read,read,join,together,Int.cast_add,mul_add]

theorem opposite (o : Outs n) (P Q : List (Outs n)) :
    val (line (P++o::(fun i => !o i)::Q))=val (line (P++Q)) := by
  have h : line (o::(fun i => !o i)::Q)=row o ++ (row (fun i => !o i) ++ line Q) := rfl
  rw [join,join,h,together,together,together,together,reversed]
  omega

theorem restored (o : Outs n) (P Q : List (Outs n)) :
    atEnd (line (P++o::(fun i => !o i)::Q))=
    atEnd (Later048.later (2*n) (line (P++Q))) := by
  rw [equal,(Later048.time _ _).1,(Later048.time _ _).2,opposite,width,width]
  simp only [List.length_append,List.length_cons]
  exact ⟨by ring,trivial⟩

theorem zeroes {eps : ℝ} (he : 0<eps) (P Q : List (Outs n)) :
    familyReading eps P=familyReading eps Q ↔
      ∀ t : Tape, blank (done (t++line P)) ↔ blank (done (t++line Q)) := by
  rw [←linked,←linked,read,read,←cancellation,signed]
  constructor
  · intro h
    exact_mod_cast mul_left_cancel₀ he.ne' h
  · intro h
    rw [h]

end Astra.Bill050
