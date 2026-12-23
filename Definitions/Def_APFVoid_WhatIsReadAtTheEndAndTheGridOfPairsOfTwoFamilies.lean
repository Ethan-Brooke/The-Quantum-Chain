/-
name: APFVoid_WhatIsReadAtTheEndAndTheGridOfPairsOfTwoFamilies
title: What is read at the end and the grid of pairs of two families
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 039, two families and one measured answer on 096 (Closet void/two-families-096), 23 December 2026, 14:34. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: observations, measured, finalRoom, unit, Family, pad, encounter, grid, J, score. No list and no count is given to the reader.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheOfferForOnePairAndTheFlightOfAListOfPairs
import Theorems.Thm_APFVoid_One_contact_and_one_flight_for_each_pair_with_the_marks_put_back_each_time_makes_any_list_of_pairs_at_three_units_with_the_answers_told_in_laps

set_option autoImplicit false

noncomputable section

namespace Astra.JointReading096

open APFPaper1.Continuation APFOne

open Seeker.Dispatch (Room keys)

open EmissionMultiplicity (source)

open OccupiedFlight (charge)

open JointFlight096 (Slot route code)

open TwoInputs096 (Phase answer lamp)

open RailReading096 (Profile read)

open RailReference096 (ending reference signal)

open FamilyRule096 (total)

open TwoRouteCounts096 (probe)

open RouteRim096 (diagonal)

/-- Only output-dependent quantities are defined below. Neither input list
    nor the number of slots is an argument of the decoder. -/
def observations (C : NNReal) (l : List Slot) : Profile := fun way =>
  {n | ∃ s, InClass C gTwo source ⟨gTwo,(route l).append
    (.single (probe way (diagonal (if way then (n:ℤ) else -(n:ℤ))) s))⟩}

def measured (C : NNReal) (l : List Slot) := read (observations C l)

def finalRoom (l : List Slot) := ending (l.map code)

def unit : Slot → ℤ
  | none => 0
  | some p => answer p

/-- The two presentations are independently padded. Pair every position
    of the first list with every position of the second, exactly once. -/
abbrev Family := List Phase

def pad (n : ℕ) (a : Family) := a.map some ++ List.replicate (n-a.length) (none : Option Phase)

def encounter (x y : Option Phase) : Slot := x.bind fun a => y.map fun b => (a,b)

def grid (n m : ℕ) (a b : Family) : List Slot :=
  (pad n a).flatMap fun x => (pad m b).map (encounter x)

def J (C : NNReal) (n m : ℕ) (a b : Family) : ℤ := measured C (grid n m a b)

def score (a b : Family) : ℤ := (a.map fun x => (b.map fun y => answer (x,y)).sum).sum

end Astra.JointReading096
