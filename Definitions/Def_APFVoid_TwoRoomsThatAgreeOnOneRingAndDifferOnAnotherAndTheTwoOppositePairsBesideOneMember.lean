/-
name: APFVoid_TwoRoomsThatAgreeOnOneRingAndDifferOnAnotherAndTheTwoOppositePairsBesideOneMember
title: Two rooms that agree on one ring and differ on another, and the two opposite pairs beside one member
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/multiplicity_096 and opposite_deletion, 22 December 2026, on his yes of 09:46 to MSG builder 615; research,
 carried under record 196. Definitions are placed apart from theorems, and a definition's "private" is dropped for that. No statement is changed.
status: definitions only.
statement: in words.
 1. ringAt, spin, relative: one ring of an outputs, a turn inside a ring, and one ring read against another.
 2. mixed: two outputs that agree on some ring and differ on some ring.
 3. offered, loadFromBlank, make: the two preparations, and the hold that makes them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBuilder_HeldRingsMadeOfAnythingTheirStatesWhenAFragmentRunsAndWhatCanFollow

set_option autoImplicit false

namespace Astra.HeldPairDeletion

open APFPaper1.Continuation APFSib.MobiusOccupant.ContextHoldReach APFBuilder.K1OnHeldRings

open APFSib.HeldRingWorld APFBuilder.OccupantRebuilt

variable {n : ℕ}

def ringAt (o : Outs n) (i : Fin n) := (o (i,false),o (i,true))

def spin (b c : Bool) (v : Bool × Bool) :=
  if b then (xor v.2 c,xor v.1 (!c)) else (xor v.1 c,xor v.2 c)

def mixed {k : ℕ} (o p : Outs k) : Prop :=
  (∃ i,ringAt o i = ringAt p i) ∧ ∃ i,ringAt o i ≠ ringAt p i

def relative (ref v : Bool × Bool) := against ref.1 ref.2 v.1 v.2

variable (m : Made)

def menu (g : ℕ) : Finset (ℕ × Bool) := Finset.univ.image (@recOf g)

/-- Reference at zero, the same spectator on ring one, and an opposite pair
    on rings two and three. The Boolean selects which opposite pair is present. -/
def offered (b : Bool) : Outs 4 := fun p =>
  if p.1=0 then false else if p.1=1 then true else if p.1=2 then
    (if b then !p.2 else true) else (if b then p.2 else false)

def loadFromBlank (o : Outs n) : Hold n :=
  ⟨1,fun i => xor (o (i,false)) (o (i,true)),fun i => o (i,false)⟩

def make (b : Bool) : Word Fr 3 3 := .single (.hold (loadFromBlank (offered b)))

end Astra.HeldPairDeletion
