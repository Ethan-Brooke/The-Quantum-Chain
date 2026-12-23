/-
name: APFVoid_AWordTriedAfterTheOccupantsHistoryAndAfterThreeThatMissOneRecord
title: A word tried after the occupant's history and after three that miss one record
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the working record of the occupant, saturation and K1 studies of 20 and 21 December 2026, Closet void/occupant-foundation-history, filed on main 23 December (message 033); research, carried under record 196.
 Definitions are placed apart from theorems, and "private" is dropped where that needs it. No statement is changed.
status: definitions only.
statement: in words.
 fits, eligible, raw, trials, failures, unitProbe: the trials, the condition, and the histories after which the word fails. pool: the four records at hand. selectedParts, barePair: which parts a protocol keeps, and the bare read of the
 pair.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheThreeRecordsOfTheOccupantAsOneRecordPartsAndFourFullHistories
import Theorems.Thm_APFVoid_on_a_full_original_history_whether_one_more_original_part_is_allowed_tells_exactly_whether_its_record_is_kept_and_four_full_histories_show_it

set_option autoImplicit false

namespace Astra.RecognizeProbe097

open APFPaper1.Continuation APFOne APFOne.OccupiedFlight

open APFOne.TicksBeforePair (site)

open Astra.SaturatedHistories

def fits {k : Ctx} (gridAllowance : NNReal) (trial : Option Carried) (q : Word Fr gTwo k) : Prop :=
  InClass gridAllowance gTwo (occTwo site) ⟨k, (history trial).append q⟩

def eligible {k : Ctx} (q : Word Fr gTwo k) : Prop :=
  fits 1 none q ∧ ∀ i, fits 2 (some i) q

def trials : Finset Carried := {.pair, .first, .second}

open Classical in
noncomputable def failures {k : Ctx} (q : Word Fr gTwo k) : Finset Carried :=
  trials.filter (fun i => ¬ fits 1 (some i) q)

def unitProbe {k : Ctx} (q : Word Fr gTwo k) : Prop :=
  eligible q ∧ (failures q).card = 1

def raw {k : Ctx} (m : Option Carried) (q : Word Fr gTwo k) :=
  ∃ z, Executes step ((history m).append q) (occTwo site) z

def pool : Finset (Rec gTwo) :=
  {record .pair, record .first, record .second, Sum.inl spareAddress}

def selectedParts (g : Bool) (H : Finset Place) : Finset Carried :=
  trials.filter fun t => (match t with
    | .pair => g
    | .first => decide (0 ∈ H)
    | .second => decide (1 ∈ H) : Bool) = true

def barePair : LocalWord := .single (.grid _ (.rdPair (0, 0) site false))

end Astra.RecognizeProbe097
