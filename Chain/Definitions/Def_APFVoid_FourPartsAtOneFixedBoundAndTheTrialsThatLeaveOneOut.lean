/-
name: APFVoid_FourPartsAtOneFixedBoundAndTheTrialsThatLeaveOneOut
title: Four parts at one fixed bound, and the trials that leave one out
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the working record of the occupant, saturation and K1 studies of 20 and 21 December 2026, Closet void/occupant-foundation-history, filed on main 23 December (message 033); research, carried under record 196.
 Definitions are placed apart from theorems, and "private" is dropped where that needs it. No statement is changed.
status: definitions only.
statement: in words.
 run, fits, word, four, exceptFor, calibrated: words made of four parts at three units, and the condition by threes. bare, maker, native, address: the original parts and their records. ready, wayBit, readWay: what the grid keeps. failedAt,
 failedRows: the trials that do not fit. swapWire, flipCells, roundTrip, common, paidPair, paidSecond: two histories with one end. otherWay: a record outside the four.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheThreeRecordsOfTheOccupantAsOneRecordPartsAndFourFullHistories
import Theorems.Thm_APFVoid_on_a_full_original_history_whether_one_more_original_part_is_allowed_tells_exactly_whether_its_record_is_kept_and_four_full_histories_show_it

set_option autoImplicit false

namespace Astra.Fixed097

open APFPaper1.Continuation APFOne APFOne.OccupiedFlight APFPaper6 APFPaper6.TurnRule3

open APFOne.TicksBeforePair (site)

open Astra.SaturatedHistories

abbrev Label := Fin 4

abbrev Menu := Label → LocalWord

def run {k : Ctx} (w : Word Fr gTwo k) := ∃ z, Executes step w (occTwo site) z

def fits {k : Ctx} (w : Word Fr gTwo k) := InClass 1 gTwo (occTwo site) ⟨k,w⟩

def word (g : Menu) : List Label → LocalWord
  | [] => .nil _
  | i :: is => (g i).append (word g is)

def four := List.finRange 4

def exceptFor (i : Label) := four.filter (· ≠ i)

def calibrated (g : Menu) :=
  (∀ i, fits (word g (exceptFor i))) ∧ run (word g four) ∧ ¬ fits (word g four)

def bare : LocalWord := .single (.grid _ (.rdPair (0,0) site false))

abbrev maker : Fr gTwo gTwo := .grid _ (.mk (0,0) true site true)

def native : Menu := ![probe .pair, probe .first, probe .second, Word.single maker]

def address : Label → Rec gTwo := ![record .pair,record .first,record .second,Sum.inl spareAddress]

def ready (s : St gTwo) := s.1.1 pairAddress = true ∧ (s.1.2 site site).1.y = 1

def wayBit (s : St gTwo) := s.1.1 spareAddress

open Classical in
noncomputable def failedAt (g : Menu) (w : LocalWord) : Finset Label :=
  Finset.univ.filter (fun i => ¬ fits (w.append (word g (exceptFor i))))

noncomputable abbrev failedRows := failedAt native

def readWay : LocalWord := .single (.grid _ (.rd (0,0) true site true))

open APFMark.Inside (twoModulators Wire)

open LawsOfForm (Expr Form)

/-- One native wire exchanges the two listed cells and copies every interior cell. -/
def swapWire : Wire twoModulators.dims :=
  (![Expr.var 1, Expr.var 0], fun j => .var (2 + j.val))

def flipCells : Fr gTwo gTwo := .marks _ (.wire _ swapWire)

def roundTrip : LocalWord := .cons flipCells (.single flipCells)

def common : LocalWord := word native [3,1]

def paidPair : LocalWord := common.append bare

def paidSecond : LocalWord := common.append roundTrip

/-- One actual paid record outside the four-address pool. Every omission trial
    can execute after it and every complete trial exceeds the fixed budget. -/
def otherWay : LocalWord := .single (.grid _ (.mk (0,0) false site false))

end Astra.Fixed097
