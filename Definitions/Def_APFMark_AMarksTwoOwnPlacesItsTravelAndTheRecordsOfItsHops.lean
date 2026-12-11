/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFMark_AMarksTwoOwnPlacesItsTravelAndTheRecordsOfItsHops
title: In the world of several places: a mark with two own places and the side it is on, the places where a process leaves a mark when given nothing, a mark carried along a path of places by hops, the records of those hops, the path to and fro, and the place of a side in a context of two places
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's words of 2026-11-26, 07:00 Pacific time ("Yes, do that and let’s pull as much of our
 previous work into the world as we can on this pass…"), given to this seat's question "Shall I tie the
 hop to the two sides of one mark next, so that recorded turns can be counted?" A direction. No ruling.
 CONSULTED FIRST. Def_APFMark_TheCrossingInTheWorldOfSeveralPlaces (this seat's, pass 198), whose hop
 these definitions use. Def_APFPaper6_MarkWorldSourceData (this seat's, 2026-11-20), where a mark has a
 record for each of its two sides. Thm_APFPaper1_Records_turns_that_each_take_a_new_record_... (pass
 194), whose count these definitions are shaped to meet.
status: SUPPLIED. Every item is a TYPING CHOICE of this seat and none is ruled. Supplied: that a mark of
 two sides is two places of a context with one of them marked; that turning it over is a hop between
 them; that the records of a run of hops are the places where some hop of the run leaves a mark when it
 is given nothing, each counted once. That last reading was first tested at pass 196 and is not ruled.
statement: definitions only, and no claim.
contents: onSide: a mark with two own places is on the side of the first. leavesMarkAt: the places where
 a process leaves a mark when it is given nothing. travel: a state after a number of hops along a path
 of places. recordsOfTravel: the records of those hops. toAndFro: the path to and fro between two
 places. sidePlace: the place of a side, in a context of two places.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFMark_TheCrossingInTheWorldOfSeveralPlaces

set_option autoImplicit false
namespace APFMark.Places

open LawsOfForm

/-- A mark with two own places `a` and `b` is on the side of `a` in a state: `a` is marked and `b` is
not. -/
def onSide (g : Nat) (a b : Fin (g + 1)) (x : Row g) : Prop :=
  value (x a) = true ∧ value (x b) = false

/-- The places where a process leaves a mark when it is given nothing. -/
def leavesMarkAt (g : Nat) (c : Proc g) : Finset (Fin (g + 1)) :=
  Finset.univ.filter (fun j => value (fill (c j) Form.blank) = true)

/-- A mark carried along a path of places by hops: the state after `j` hops. -/
def travel (g : Nat) (a : Nat → Fin (g + 1)) (x : Row g) : Nat → Row g
  | 0 => x
  | j + 1 => runProc g (hop g (a j) (a (j + 1))) (travel g a x j)

/-- The records of the first `j` hops along a path: the places where some hop of them leaves a mark
when it is given nothing, each counted once. -/
def recordsOfTravel (g : Nat) (a : Nat → Fin (g + 1)) : Nat → Finset (Fin (g + 1))
  | 0 => ∅
  | j + 1 => recordsOfTravel g a j ∪ leavesMarkAt g (hop g (a j) (a (j + 1)))

/-- The path to and fro between two places. -/
def toAndFro (g : Nat) (a b : Fin (g + 1)) : Nat → Fin (g + 1) :=
  fun j => if j % 2 = 0 then a else b

/-- The place of a side of a mark, in a context of two places. -/
def sidePlace : Bool → Fin 2 := fun s => if s then 0 else 1

end APFMark.Places
