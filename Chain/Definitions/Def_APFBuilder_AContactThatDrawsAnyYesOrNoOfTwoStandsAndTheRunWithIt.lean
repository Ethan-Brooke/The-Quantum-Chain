/-
name: APFBuilder_AContactThatDrawsAnyYesOrNoOfTwoStandsAndTheRunWithIt
title: A contact that draws any yes or no of two stands and the run with it
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, any contact in the place of Void 039s (Closet builder/650), 23 December 2026, 14:43. Research, carried under record 196. Definitions are placed apart from theorems.
status: definitions only.
statement: in words.
 Defined here: stand, form, link, joined, meet, answer, pick, contact, code, laps, leg, route, observations, measured, finalRoom, unit, J, score. The steps from the flight on are those of Void 039.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFVoid_On_one_original_launch_the_answer_for_two_families_adds_in_each_cancels_in_each_passes_both_comparisons_and_leaves_nothing_of_either_member_alone
import Theorems.Thm_APFSeeker_the_sign_code_tests_precisely_the_balanced_product

set_option autoImplicit false

noncomputable section

namespace APFBuilder.AnyContact650

open APFPaper1.Continuation APFOne APFPaper6 LawsOfForm

open Astra

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Interface149 (eight)

open Seeker.Keep233 (bitAt selectE literal)

open Seeker.Lineage091 (move91)

open EmissionMultiplicity (W kept state source)

open HeldPortGate (acted applyWire)

open TwoInputs096 (Phase Pair prep ready twoHeld)

open TwoRouteCounts096 (advance probe)

open FamilyFlight096 (Plan Row delay)

open LocalFlights096 (duration)

open RailReference096 (ending reference signal)

open RailReading096 (Profile read)

open RouteRim096 (diagonal)

open RailPulse096 (ask)

open FamilyRule096 (total)

open JointFlight096 (Slot)

open JointReading096 (Family pad encounter grid width)

open APFMark.Inside (Wire twoModulators)

/-- how a ring stands, from its two outputs -/
def stand (a b : Bool) : Phase := if a = eight 0 3 ∧ b = eight 0 7 then 0 else if a = eight 1 3 ∧ b = eight 1 7 then 1 else
  if a = eight 2 3 ∧ b = eight 2 7 then 2 else 3

/-- the form that draws `f` of the four outputs of the two -/
def form (f : Pair → Bool) : Expr :=
  let last := fun a b c => selectE (.var 19) (literal (f (stand a b,stand c true))) (literal (f (stand a b,stand c false)))
  let third := fun a b => selectE (.var 15) (last a b true) (last a b false)
  let second := fun a => selectE (.var 10) (third a true) (third a false)
  selectE (.var 6) (second true) (second false)

/-- one free wire: it draws that form in cell 13 and leaves the rest -/
def link (f : Pair → Bool) : Wire twoModulators.dims := (fun i => .var i.val,fun j => if j = 13 then form f else .var (2+j.val))

def joined (f : Pair → Bool) (s : Room) (p : Pair) := acted (link f) (ready s p)

def meet (f : Pair → Bool) (p : Pair) := (prep p).append (applyWire (link f))

variable (f : Pair → Bool)

/-- plus one for yes and less one for no -/
def answer (p : Pair) : ℤ := if f p then 1 else -1

/-- The question sees just the one stored output, cell 13. -/
def pick (p : Pair) (x : Bool) :=
  ((meet f p).append (ask 1 false x)).append HeldRoute096.clean

def contact : Slot → W
  | none => .nil _
  | some p => pick f p (f p)

def code : Slot → Row
  | none => (1,1)
  | some p => (if f p then 2 else 0,1)

def laps : Slot → ℕ
  | none => 4
  | some p => if f p then 6 else 2

def leg (s : Slot) := ((contact f s).append (EmissionMultiplicity.run (laps f s))).append (UnitTests096.trip 4)

def route : List Slot → W
  | [] => RailReference096.withReference []
  | s::ss => (route ss).append (leg f s)

/-- Only output-dependent quantities are defined below. Neither input list
    nor the number of slots is an argument of the decoder. -/
def observations (C : NNReal) (l : List Slot) : Profile := fun way =>
  {n | ∃ s, InClass C gTwo source ⟨gTwo,(route f l).append
    (.single (probe way (diagonal (if way then (n:ℤ) else -(n:ℤ))) s))⟩}

def measured (C : NNReal) (l : List Slot) := read (observations f C l)

def finalRoom (l : List Slot) := ending (l.map (code f))

def unit : Slot → ℤ
  | none => 0
  | some p => answer f p

def J (C : NNReal) (n m : ℕ) (a b : Family) : ℤ := measured f C (grid n m a b)

def score (a b : Family) : ℤ := (a.map fun x => (b.map fun y => answer f (x,y)).sum).sum

end APFBuilder.AnyContact650
