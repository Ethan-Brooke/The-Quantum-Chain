/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 150
name: APFSeeker_TheSplitForModulatorIdentification
title: Split in the modulator identification
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 150, Split150.lean and its original source and build records.
statement: Defines split data for modulator identification, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_held_grid_statements_for_held_ring_and_original_service

set_option autoImplicit false

open LawsOfForm APFPaper1.Continuation APFOne

open APFMark.Inside (Wire twoModulators modulator runWire feedBack firstRingWire secondRingWire
  firstCellIn secondCellIn firstOf secondOf readsCell ringWireIn cellIn)

open APFMark.Wired

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room)

open Seeker.Domain089 (context89)

namespace Seeker.Split150

def feedbackWire (k : Fin 2) : Wire twoModulators.dims :=
  if k = 0 then feedBack twoModulators 0 0 else feedBack twoModulators 1 9

def ringWire (k : Fin 2) : Wire twoModulators.dims :=
  if k = 0 then firstRingWire firstCellIn else secondRingWire secondCellIn

def feedback (k : Fin 2) : Fr gTwo gTwo := .marks (0,0) (.wire twoModulators (feedbackWire k))

def tick (k : Fin 2) : Fr gTwo gTwo := .marks (0,0) (.wire twoModulators (ringWire k))

def pre (k : Fin 2) : Word Fr gTwo gTwo :=
  .cons (feedback k) (.cons (tick k) (.single (tick k)))

def tail (k : Fin 2) : Word Fr gTwo gTwo := .cons (tick k) (.single (tick k))

def split (k : Fin 2) : Word Fr gTwo gTwo := (pre k).append (tail k)

def mid (k : Fin 2) (s : Room) : Room := act (tick k) (act (tick k) (act (feedback k) s))

end Seeker.Split150
