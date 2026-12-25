/-
name: APFSib_WhatADrawnFormReadsAndTheRingMovesARunOfCrossingsMakesOnItWithTheTwoMovers
title: What a drawn form reads and the ring moves a run of crossings makes on it with the two movers
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: reads, asOuts, runs, howMany, alike, twoMovers. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSib_K1_to_K5_and_the_closing_theorem_hold_on_the_occupant_whose_rings_are_Spencer_Browns_modulators_started_settled_side_by_side
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.GroupTheory.Perm.Fin
import Definitions.Def_APFSib_RingsAndMoversDrawnInMarksWithTheLinesThatAreCrossedAndTheStagesOfACrossing
import Theorems.Thm_APFSib_In_a_form_of_rings_and_movers_drawn_in_marks_each_crossing_settles_again_and_it_knocks_one_ring_or_moves_the_rings_as_its_mover_says_and_nothing_else

set_option autoImplicit false

namespace APFSib.TheMoverDrawn

open APFSib.MobiusOccupant.ContextHoldReach (Outs mono cknock)

open APFSib.HeldRingWorld (Hold)

open APFBuilder.OccupantRebuilt (Made)

variable {N m : ℕ} (τ : Fin m → Equiv.Perm (Fin N))

/-- the listed outputs of the form: marks 3 and 7 of each ring -/
def reads (x : Form N m) : Outs N := fun q => if q.2 then (x q.1).1.s7 else (x q.1).1.s3

def asOuts (p : Fin N → Out) : Outs N := fun q => if q.2 then (p q.1).2 else (p q.1).1

/-- what a run does to the outputs -/
def runs (w : List (Name N m)) (p : Fin N → Out) : Fin N → Out := w.foldl (fun q ℓ => doesTo τ ℓ q) p

/-- how many knocks a hold's two letters say -/
def howMany (b c : Bool) : ℕ := if b then (if c then 1 else 3) else (if c then 2 else 0)

variable (gen : Subgroup.closure (Set.range τ) = ⊤)

/-- how many listed outputs two readings have alike: what K1's table counts -/
def alike (o o' : Outs N) : ℕ := (Finset.univ.filter fun q => o q = o' q).card

/-- two movers, whatever the number of rings: every ring one place on, and the first two changed over -/
def twoMovers (g : ℕ) : Fin 2 → Equiv.Perm (Fin (g + 1)) := ![finRotate (g + 1), Equiv.swap 0 1]

open APFBuilder.AnyRule APFSib.K1Experiments APFSib.OnMarks

variable [ru : AfterARecord] (e : NNReal) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K5OnTheOccupant

end APFSib.TheMoverDrawn
