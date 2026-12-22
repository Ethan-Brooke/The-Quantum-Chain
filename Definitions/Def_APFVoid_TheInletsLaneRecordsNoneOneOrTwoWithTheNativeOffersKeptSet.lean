/-
name: APFVoid_TheInletsLaneRecordsNoneOneOrTwoWithTheNativeOffersKeptSet
title: The inlet's lane records, none, one or two, with the native offer's kept set
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: definitions only.
statement: in words.
 1. frontWord, ports, total, dial: the lane words by how many keep a record, their addresses, the whole set, the setting.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheComparerOnABlankLaneTheMatchedRereadAndTheWholeKeptSet
import Theorems.Thm_APFVoid_one_common_word_that_runs_on_both_signs_leaves_equal_books_so_the_two_offered_words_are_needed_to_record_the_sign
import Theorems.Thm_APFVoid_either_sign_leaves_its_own_positive_record_and_its_matched_reread_runs_after_the_keeper_at_four_or_five_epsilon

set_option autoImplicit false

namespace Astra.NativeInletBill093

open APFPaper1.Continuation APFPaper6 APFOne

open OccupiedFlight (charge charge_append)

open Seeker.Trial150 (LocalWord)

open Seeker.Orbit101 (lapCharge101)

open Seeker.Contact (Memory)

open Seeker.Dispatch (keys)

open NativeKeeper093

open InletRecords093 (oldKey LedgerKey tag sample)

open TwoPortMarks093 (front)

open KeptSign093 (settingWord controlRoom)

open PortDelivery093 (start)

open InletControl093 (handoff command setting)

open NativeFringe093 (input)

/-- The number of inlet witnesses follows from the actual lane words. -/
def frontWord (count : Fin 3) (i : Fin 4) : Word MarkWorld.Fr 0 1 :=
  if count=2 then sample i else front (count=1) i

def ports (count : Fin 3) : Finset LedgerKey :=
  Finset.univ.biUnion fun i => (MarkWorld.resource 0 ⟨1,frontWord count i⟩).map (tag i)

noncomputable def total (w : LocalWord) (n : Fin 3) (d t : Bool) : Finset LedgerKey :=
  (charge (w.append (offer d t))).map oldKey ∪ ports n

def dial (d : Bool) : Fin 4 := if d then 2 else 0

end Astra.NativeInletBill093
