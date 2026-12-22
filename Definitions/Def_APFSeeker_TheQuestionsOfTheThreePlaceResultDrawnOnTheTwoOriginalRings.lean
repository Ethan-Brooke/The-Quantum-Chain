/-
name: APFSeeker_TheQuestionsOfTheThreePlaceResultDrawnOnTheTwoOriginalRings
title: The questions of the three-place result, drawn on the two original rings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Seeker (355), Closet branch seeker/355-two-place-receiver-20261221, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. pad: the two rings with a third place, blank. slot, pull: each cell of the three-place result, and each expression on it, as an
    expression on the two rings. result: the form it draws.
 2. ask, probe: the question for one answer, and the word that draws it, reads it and draws the cell's own form back.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_tap_statements_for_modulator_identification
import Definitions.Def_APFSeeker_AContextOfThreeRingPlacesTheCopyOfTheSecondRingAndItsTurnByTheFirstsMark
import Theorems.Thm_APFSeeker_in_a_context_of_three_ring_places_the_second_ring_is_copied_to_the_third_and_the_copy_is_turned_over_just_when_the_firsts_mark_is_drawn_both_rings_left_as_they_were

set_option autoImplicit false

namespace Seeker.Query355

open LawsOfForm APFPaper1.Continuation APFOne

open APFMark.Inside (twoModulators drawCell secondOf)

open Third354 (three sources finish)

open Dispatch (Room keys)

open Contact (Memory)

open OccupiedFlight (charge)

open Tap150 (post postWire readZero postAction withZero)

/-- The extra place can start with any forms, since copy overwrites them. -/
def pad (m : Memory) : Third354.State :=
  (fun i => if h : i.val < 2 then m.1 ⟨i.val,h⟩ else .blank,
   fun j => if h : j.val < 18 then m.2 ⟨j.val,h⟩ else .blank)

/-- In the three-place picture 0..2 are listed, 3..20 are the original
interiors, and 21..29 are the third interior. Use the actual second output
expressions of Builder's conditional wire for this last block. -/
def slot (n : Nat) : Expr :=
  if n < 2 then .var n
  else if n = 2 then .var 1
  else if n < 21 then .var (n - 1)
  else if h : n < 30 then Builder.TurnsOver602.over.2 ⟨n - 12, by
    change n - 12 < 18
    omega⟩
  else .blank

def pull : Expr → Expr
  | .blank => .blank
  | .var n => slot n
  | .cross e => .cross (pull e)
  | .beside x y => .beside (pull x) (pull y)

def result (m : Memory) (e : Expr) := drawCell twoModulators.dims m (pull e)

def ask (e : Expr) (b : Bool) := if b then pull e else Expr.cross (pull e)

def probe (a : Form) (e : Expr) (b : Bool) : Word Fr gTwo gTwo :=
  .cons (post (ask e b)) (.cons readZero (.single (post (embed a))))

end Seeker.Query355
