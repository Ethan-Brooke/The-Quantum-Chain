/-
name: APFVoid_FullHistoriesThatFirstFitAtAnAllowanceAndFourThatEachMissOneRecord
title: Full histories that first fit at an allowance, and four that each miss one record
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the working record of the occupant, saturation and K1 studies of 20 and 21 December 2026, Closet void/occupant-foundation-history, filed on main 23 December (message 033); research, carried under record 196.
 Definitions are placed apart from theorems, and "private" is dropped where that needs it. No statement is changed.
status: definitions only.
statement: in words.
 admits, runsWord, enters, exchange: what fits, and first fits, at an allowance, and two that differ by one record. Family, allFour, calibrationFamily, controlled: four histories, and the conditions. good, preserves, maker, index,
 originalFamily, hidden: the original four and two more. star: the sets of the control.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheThreeRecordsOfTheOccupantAsOneRecordPartsAndFourFullHistories
import Theorems.Thm_APFVoid_on_a_full_original_history_whether_one_more_original_part_is_allowed_tells_exactly_whether_its_record_is_kept_and_four_full_histories_show_it

set_option autoImplicit false

namespace Astra.Exchange097

open APFPaper1.Continuation APFOne APFOne.OccupiedFlight APFPaper6

open APFPaper6.TurnRule3

open APFOne.TicksBeforePair (site)

open Astra.SaturatedHistories

def admits {k : Ctx} (grid : ℕ) (w : Word Fr gTwo k) : Prop :=
  InClass (grid : NNReal) gTwo (occTwo site) ⟨k, w⟩

def runsWord {k : Ctx} (w : Word Fr gTwo k) : Prop := ∃ z, Executes step w (occTwo site) z

/-- First fits when the grid allowance increases from n to n+1.
    The two modulator units are included at both settings. -/
def enters {k : Ctx} (n : ℕ) (w : Word Fr gTwo k) := ¬ admits n w ∧ admits (n+1) w

def exchange (p q : LocalWord) := enters 0 p ∧ enters 0 q ∧ enters 1 (p.append q)

abbrev Family := Fin 4 → LocalWord

def allFour (h : Family) : LocalWord := (((h 0).append (h 1)).append (h 2)).append (h 3)

def calibrationFamily (h : Family) : Prop :=
  (∀ i, enters 0 (h i)) ∧
  (∀ i j, i ≠ j → enters 1 ((h i).append (h j))) ∧ admits 2 (allFour h)

def controlled {k : Ctx} (h : Family) (w : Word Fr gTwo k) :=
  admits 1 ((h 0).append w) ∧ ∀ i, admits 2 ((h i).append w)

def good (s : St gTwo) :=
  s.1.1 pairAddress = true ∧ (s.1.2 site site).1.y = 1

def preserves (w : LocalWord) :=
  ∀ s, good s → ∃ z, Executes step w s z ∧ good z

abbrev maker (way : Bool) : Fr gTwo gTwo := .grid _ (.mk (0,0) way site way)

def index : Fin 4 → Option Carried := ![none, some .pair, some .first, some .second]

def originalFamily (i : Fin 4) := history (index i)

def hidden (way : Bool) : LocalWord := (Word.single (maker way)).append (parts false {0,1})

def star (i : Fin 4) : Finset ℕ := {0, 1, i.val+2}

end Astra.Exchange097
