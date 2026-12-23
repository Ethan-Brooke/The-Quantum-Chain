/-
name: APFVoid_TheThreeRecordsOfTheOccupantAsOneRecordPartsAndFourFullHistories
title: The three records of the occupant as one-record parts, and four full histories
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the working record of the occupant, saturation and K1 studies of 20 and 21 December 2026, Closet void/occupant-foundation-history, filed on main 23 December (message 033); research, carried under record 196.
 Definitions are placed apart from theorems, and "private" is dropped where that needs it. No statement is changed.
status: definitions only.
statement: in words.
 Carried, record: the pair and the two modulators, and the record of each. lit, row, parts: the pair's book entry, and an original protocol that keeps chosen parts. probe: one part. places, usePair, history, expected: the occupant's own
 history and three that miss one record and spend its unit elsewhere.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_the_097_certificate_at_the_physical_representative_with_the_original_alignment_service_and_whole_three_key_bill

set_option autoImplicit false

namespace Astra.SaturatedHistories

open APFPaper1.Continuation APFOne APFOne.OccupiedFlight

open APFOne.TicksBeforePair (site)

open APFPaper6

open APFMark.Inside (twoModulators)

inductive Carried where | pair | first | second
  deriving DecidableEq

abbrev Place := Fin (twoModulators.dims.1 + 1)

abbrev LocalWord := Word Fr gTwo gTwo

abbrev pairAddress := TiedGrid.pairRec (0, 0) site false

abbrev spareAddress := TiedGrid.wayRec true (0, 0) site true

def record : Carried → Rec gTwo
  | .pair => .inl pairAddress
  | .first => .inr 0
  | .second => .inr 1

def lit (z : St gTwo) := z.1.1 pairAddress = true

abbrev makeSpare : Fr gTwo gTwo := .grid _ (.mk (0, 0) true site true)

abbrev readPair : Fr gTwo gTwo := .grid _ (.rdPair (0, 0) site false)

def row (H : Finset Place) : Fr gTwo gTwo :=
  .marks _ (.wire _ (APFMark.Inside.prWire twoModulators.dims
    (APFMark.Inside.marksAt twoModulators H)))

-- The concrete word of the original pPartTwo protocol at either grid choice.

def parts (grid : Bool) (H : Finset Place) : LocalWord :=
  if grid then .cons readPair (.single (row H)) else .single (row H)

def probe : Carried → LocalWord
  | .pair => parts true ∅
  | .first => parts false {0}
  | .second => parts false {1}

def places : Option Carried → Finset Place
  | some .first => {1}
  | some .second => {0}
  | _ => {0, 1}

def usePair (missing : Option Carried) : Bool := decide (missing ≠ some .pair)

def history (missing : Option Carried) : LocalWord :=
  let servicePart := parts (usePair missing) (places missing)
  if missing.isSome then .cons makeSpare servicePart else servicePart

def expected (missing : Option Carried) : Finset (Rec gTwo) :=
  (if missing.isSome then {Sum.inl spareAddress} else ∅) ∪
  ((if usePair missing then {Sum.inl pairAddress} else ∅) ∪ (places missing).map (inrE gTwo))

end Astra.SaturatedHistories
