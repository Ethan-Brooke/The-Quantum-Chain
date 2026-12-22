/-
name: APFBuilder_TheWireByWhichTheFirstsMarkTurnsTheSecondRingOverAndOneMomentOfTheTwo
title: The wire by which the first's mark turns the second ring over, and one moment of the two
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, Closet builder/602, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. both, firstsMark, secondsDrive, when, over: the expressions and the wire, on the pattern of Seeker 220.
 2. turnedOver, word, flips: its act on a memory, the word, and its act on eight marks. moment: the act, and the first's step.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_AConditionalTurnOnTheHeldRingAndItsTwoOppositePairs
import Theorems.Thm_APFMark_the_feed_back_of_a_mark_into_the_cell_inside_it_is_the_wave_unheld_the_side_turns_over_at_every_step_and_held_by_its_record_the_side_stays_while_the_wave_runs_on_unseen
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

set_option autoImplicit false

namespace Builder.TurnsOver602

open LawsOfForm APFPaper1.Continuation APFOne

open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf drawCell cellReads)

open APFOne.OccupiedFlight (charge)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open Seeker.Fiber220 (toggle)

open APFPaper5.K1.SideAndRing (held knock)

/-- Both marked, as an expression. -/
def both (a b : Expr) : Expr := .cross (.beside (.cross a) (.cross b))

/-- The first's mark, its cell 3; and the second's drive. -/
def firstsMark : Expr := .var 6

def secondsDrive : Expr := .var 11

/-- When the second's cell `k` is turned over: with the first's mark; and for four of the cells with the second's drive as well. -/
def when (k : ℕ) : Expr :=
  if k = 0 ∨ k = 4 then both firstsMark (.cross secondsDrive)
  else if k = 1 ∨ k = 5 then both firstsMark secondsDrive else firstsMark

/-- The wire. The listed cells, the whole first ring and the second's drive are redrawn as they are. -/
def over : Wire twoModulators.dims :=
  (fun i => .var i.val, fun j => if 10 ≤ j.val then toggle (when (j.val - 10)) (.var (2 + j.val)) else .var (2 + j.val))

def turnedOver (m : Memory) : Memory := runWire twoModulators.dims over m

/-- The wire as a word of the original world. -/
def word : Word Fr gTwo gTwo := Word.single (.marks (0,0) (.wire twoModulators over))

instance heldIsDecidable : DecidablePred held := fun r => by unfold held; infer_instance

/-- What the wire does to eight marks, given the first's mark and the drive. -/
def flips (p d : Bool) (r : Fin 8 → Bool) : Fin 8 → Bool := fun k =>
  xor (if k = 0 ∨ k = 4 then p && !d else if k = 1 ∨ k = 5 then p && d else p) (r k)

/-- One moment: the first's mark turns the second over or not, and the first takes its own step. -/
def moment (x : APFPaper5.K1.SideAndRing.St × APFPaper5.K1.SideAndRing.St) :
    APFPaper5.K1.SideAndRing.St × APFPaper5.K1.SideAndRing.St :=
  (knock x.1, if x.1.2 3 then knock (knock x.2) else x.2)

end Builder.TurnsOver602
