/-
name: APFVoid_The_table_that_096_reads_off_the_tested_ends_of_families_is_side_by_side_in_the_tests_and_in_the_preparations_and_with_correct_tests_it_is_the_sum_of_the_separate_bills
title: The table that 096 reads off the tested ends of families is side by side in the tests and in the preparations, and with correct tests it is the sum of the separate bills
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 050, which distinctions survive the held family comparison on 096 (Closet void/held-096), 23 December 2026, 19:31. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 adds, unique, closed, one, price.
note: That it adds on both sides is proved for this table and is not said of every record. The list of visits is made from the held experiment and is not carried over by any one physical step. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheTableThat096ReadsOffTheEndsOfTestsOnPreparations
import Theorems.Thm_APFVoid_Epsilon_times_the_reading_of_the_history_made_from_a_family_is_the_centred_bill_of_the_family_it_adds_over_families_and_an_opposite_pair_adds_nothing_to_it
import Definitions.Def_APFVoid_EpsilonTimesTheSignedReadingOfTheHistoryMadeFromAFamily

set_option autoImplicit false

noncomputable section

namespace Astra.KOne050

open APFPaper1.Continuation APFOne

open APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld APFSib.K1Experiments

open APFSib.K2Readout APFSib.K1OnNRings APFSib.K1FromTheTable

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K5OnTheOccupant

open APFBuilder.Derived661 APFBuilder.Derived662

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

open APFOccupant.RingWords APFOccupant.RingWordsSpread

open Pair050 (line row width join)

variable {n : ℕ}

open APFSib.PriceOfARecord (kept pays side_by_side_is_the_members_added_up)

open APFBuilder.K1Families (ReadsSideBySide sumScore)

variable (eps : ℝ) (T : Outs n → List (Hold n))

theorem adds : ReadsSideBySide (atom eps T) (table eps T) := by
  refine ⟨fun _ _ => rfl,?_,?_⟩
  · intro E F P
    exact (congrArg (Bill050.read eps) (show ends T (E++F) P = ends T E P ++ ends T F P
      from List.flatMap_append)).trans (Bill050.side eps _ _)
  · intro E P Q
    unfold table
    induction E with
    | nil => simp [ends,Bill050.read,line,Balance046.nilVal]
    | cons o E ih =>
      have c : ∀ L, ends T (o::E) L=L.map (doneTo (T o)) ++ ends T E L :=
        fun _ => List.flatMap_cons
      rw [c,c,c,List.map_append,Bill050.side,Bill050.side,Bill050.side,Bill050.side,ih]
      ring

theorem unique : table eps T=sumScore (atom eps T) :=
  (side_by_side_is_the_members_added_up _ _).mp (adds eps T)

theorem closed (E P : List (Outs n)) :
    table eps T E P=runScore eps T E [[]] P := by
  rw [table,Bill050.linked]
  simp [runScore,endsOf,ends,holdsOf]

theorem one (hT : ∀ o, Tests (T o) o) (o p : Outs n) :
    atom eps T o p=eps * ((kept o p).card : ℝ) - eps * n := by
  rw [atom,table,Bill050.members]
  simp [ends,what_reads_marked_at_the_end _ _ _ (hT o),alike,APFSib.PriceOfARecord.kept]

theorem price (hT : ∀ o, Tests (T o) o) (o : Outs n) (P : List (Outs n)) :
    table eps T [o] P =
      pays (fun D => eps * D.card) o P - P.length * eps * n := by
  induction P with
  | nil => simp [table,ends,Bill050.read,line,pays,Balance046.nilVal]
  | cons p P ih =>
    rw [show p::P=[p]++P from rfl,(adds eps T).preps,(adds eps T).member,one eps T hT,ih]
    simp only [pays,List.singleton_append,List.length_cons,List.map_cons,List.sum_cons,
      Nat.cast_add,Nat.cast_one]
    ring

end Astra.KOne050
