/-
name: APFVoid_AKnockOfASetOfRingsWhereAWordCarriesItAndARoomWhoseDrawnReadingsAreMarked
title: A knock of a set of rings, where a word carries it, and a room whose drawn readings are marked
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, a knock carried through a delivery on held rings, Closet 7fda253ba, void/knock-through-delivery, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems, and a definition's "private" is dropped for that. No statement is changed.
status: definitions only.
statement: in words.
 1. knock, localStep, bits, move: a quarter turn of just the chosen rings, as a hold and as a word; one ring's two outputs; and their change.
 2. origin, carried: which ring each last ring came from, and the chosen rings after the word.
 3. valid: every drawn reading is marked.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Definitions.Def_APFVoid_TwoRoomsThatAgreeOnOneRingAndDifferOnAnotherAndTheTwoOppositePairsBesideOneMember
import Theorems.Thm_APFVoid_no_word_of_holds_and_draws_deletes_an_opposite_pair_held_on_open_rings_since_after_every_common_word_one_more_paid_draw_tells_the_pairs_apart

set_option autoImplicit false

namespace Astra.DeliveredKnock

open APFPaper1.Continuation APFSib.MobiusOccupant.ContextHoldReach

open APFBuilder.K1OnHeldRings APFSib.HeldRingWorld APFBuilder.OccupantRebuilt

/-- The original quarter turn on precisely the selected rings. -/
def knock {n : ℕ} (S : Fin n → Bool) : Hold n := ⟨1,S,S⟩

def localStep {g : ℕ} (S : Fin (g+1) → Bool) : Word Fr g g := .single (.hold (knock S))

def bits {n : ℕ} (z : Outs n) (i : Fin n) := (z (i,false), z (i,true))

def move (b c : Bool) (v : Bool × Bool) :=
  if b then (xor v.2 c,xor v.1 (!c)) else (xor v.1 c,xor v.2 c)

/-- Where an output ring came from, read from the executed word's syntax. -/
def origin : {g h : ℕ} → Word Fr g h → Fin (h+1) ≃ Fin (g+1)
  | _,_,.nil _ => Equiv.refl _
  | _,_,.cons (.hold a) w => (origin w).trans a.σ
  | _,_,.cons (.draw _) w => origin w

def carried {g h : ℕ} (w : Word Fr g h) (S : Fin (g+1) → Bool) :=
  fun j => S (origin w j)

def valid (m : Made) {g : ℕ} (z : StM m g) :=
  ∀ i ∈ z.2, readAgainst (m.outs g z.1) i = true

end Astra.DeliveredKnock
