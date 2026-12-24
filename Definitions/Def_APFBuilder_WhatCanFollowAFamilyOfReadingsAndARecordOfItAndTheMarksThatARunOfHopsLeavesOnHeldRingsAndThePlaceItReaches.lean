/-
name: APFBuilder_WhatCanFollowAFamilyOfReadingsAndARecordOfItAndTheMarksThatARunOfHopsLeavesOnHeldRingsAndThePlaceItReaches
title: What can follow a family of readings and a record of it and the marks that a run of hops leaves on held rings and the place it reaches
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, call 7 derived on held rings (Closet builder/661), 23 December 2026. Research, carried under record 196. Definitions are placed apart from theorems.
status: definitions only.
statement: in words.
 Defined here: Later, whatFollows, tells, outsOf, together, familyObject, onOneRing, markOf, marksOf, steps, placeOf, hopOn. By B01 what can follow is the object.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSib_K2_on_the_rebuilt_occupant_with_each_question_carrying_its_own_fixed_reference_so_what_is_returned_is_of_the_merged_classes
import Theorems.Thm_APFSib_the_four_ends_on_families_with_no_member_repeated_the_number_sum_one_drawing_K3_at_a_place_and_the_fields_end_so_call_24_is_not_reached
import Theorems.Thm_APFOne_the_grids_end_with_an_edge_the_places_runs_that_can_be_made_reach_sit_one_to_one_in_the_grid_a_horizon_by_length_gives_a_bounded_piece_and_a_ring_wider_than_twice_it_meets_it
import Definitions.Def_APFSib_BranchesOfMergedRunsEventsOfBranchesKeptApartTheirMapsAndWhatTheyReturnInWholeBills
import Definitions.Def_APFSib_StrongEquivalenceOfFamiliesOfRunsFormalSumsOfRunsAndTheTwoNullSpaces

set_option autoImplicit false

namespace APFBuilder.Derived661

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K5OnTheOccupant

open APFOriented APFOccupant.AnyRings APFSib.NoRepeats

variable {n : ℕ}

/-- a thing that can follow: a merged run, and a question after it with its own reference -/
abbrev Later (n : ℕ) : Type := Branch n × ℕ × List (List (RMove n))

/-- **What can follow a family of readings:** what each later question is paid, after each merged run. By B01 this is the object. -/
noncomputable def whatFollows (e : ℝ) (T : Outs n → List (Hold n)) (P : List (Outs n)) : Later n → ℝ :=
  fun x => paidAt e T x.2.1 (endsAfter x.1 P) x.2.2

/-- a record that could be kept of an object: that a later question is paid so much -/
noncomputable def tells (k : Later n × ℝ) (o : Later n → ℝ) : Bool := by
  classical exact decide (o k.1 = k.2)

/-- the outputs a context of the older ends reads, its marks 3 and 7 for each ring -/
def outsOf (c : CtxN n) : Outs n := fun p => (c p.1).2 (if p.2 then 7 else 3)

/-- a family of contexts at a place, its members drawn side by side -/
noncomputable def together (F : SetFamily n) : List (Outs n) := F.toList.map outsOf

/-- the object of a family of contexts: what can follow it -/
noncomputable def familyObject (e : ℝ) (T : Outs n → List (Hold n)) (F : SetFamily n) : Later n → ℝ := whatFollows e T (together F)

variable {d : ℕ}

/-- two readings that agree on one ring and are opposite on every other, side by side -/
def onOneRing (k : Fin n) (s : Bool) : List (Outs n) := [fun p => if p.1 = k then s else false, fun p => if p.1 = k then s else true]

/-- the mark a hop leaves: on its axis' own ring, plain for a hop forward and turned over for the hop back -/
def markOf (h : Fin d × Bool) : List (Outs (d + 1)) := onOneRing h.1.succ (!h.2)

/-- the marks a run of hops leaves, side by side, beside one mark on the ring that no hop touches -/
def marksOf (w : List (Fin d × Bool)) : List (Outs (d + 1)) := onOneRing 0 false ++ w.flatMap markOf

/-- how far a run of hops goes along each axis -/
def steps : List (Fin d × Bool) → Fin d → ℤ
  | [] => 0
  | h :: w => (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + steps w

/-- **the place a run of hops reaches:** what can follow the marks it leaves -/
noncomputable def placeOf (e : ℝ) (T : Outs (d + 1) → List (Hold (d + 1))) (w : List (Fin d × Bool)) : Later (d + 1) → ℝ := whatFollows e T (marksOf w)

/-- a hop, as it acts on places -/
noncomputable def hopOn (e : ℝ) (T : Outs (d + 1) → List (Hold (d + 1))) (h : Fin d × Bool) (p : Later (d + 1) → ℝ) : Later (d + 1) → ℝ := by
  classical exact if q : ∃ w, placeOf e T w = p then placeOf e T (h :: q.choose) else p

end APFBuilder.Derived661
