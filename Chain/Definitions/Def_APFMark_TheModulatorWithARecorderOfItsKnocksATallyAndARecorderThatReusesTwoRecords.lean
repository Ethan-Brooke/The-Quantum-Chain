/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFMark_TheModulatorWithARecorderOfItsKnocksATallyAndARecorderThatReusesTwoRecords
title: The modulator with a recorder of its knocks: a tally of records that the modulator and the recorder keep together, a recorded knock that takes a record not yet kept, a step of the modulator alone, a run of such moves, a recorder that reuses two records, and the book of the modulator with its tally
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 15:09 Pacific time: "yes, pull in as much as is practiical on this",
 in answer to this seat's question "Shall I start on step 1?". A direction. No ruling. Target T1 of THE ONE
 PLAN, and Sib's addendum of 15:01 on booking.
 The author's ruling of 2026-11-26 on the three ways of booking, its second way: "A step that changes what is
 recorded books its own floor, and so does its reverse."
status: SUPPLIED definitions: two test recorders set beside the modulator of the world in word form. That a
 recorded knock takes a record not yet kept is BUILT INTO the tally, and that it reuses records is BUILT INTO
 the other recorder; neither is derived. The recorder has no cells of its own here: it is given only by the
 records that it and the modulator keep together. This is one context with a second interface set beside it,
 not two contexts of marks. No declared input is consumed.
statement: WithTally; freshRec; recordedKnock; aloneStep; runMoves; recordedIn; countUp;
 recordedKnockReusing; tallyParty; bookOf.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFMark_TheWorldOfMarksWithWordsOfWiresAndReadings
import Mathlib.Data.Finset.Lattice.Fold

set_option autoImplicit false

namespace APFMark.Words

open LawsOfForm
open APFMark.Inside (modulator knockIn)

/-- The modulator with a tally: its state, and which of the records that it and the recorder keep
together are kept. -/
abbrev WithTally : Type := St modulator × Finset Nat

/-- A record not yet kept. -/
def freshRec (c : Finset Nat) : Nat := c.sup id + 1

/-- A recorded knock that takes a record not yet kept. -/
def recordedKnock (a : Expr) (s : WithTally) : WithTally :=
  (knockIn a s.1, insert (freshRec s.2) s.2)

/-- A step of the modulator alone: a wire of its context. -/
def aloneStep (w : APFMark.Inside.Wire modulator.dims) (s : WithTally) : WithTally :=
  (APFMark.Inside.runWire modulator.dims w s.1, s.2)

/-- A run of moves: `none` is a recorded knock, `some w` is a step of the modulator alone. -/
def runMoves (a : Expr) : List (Option (APFMark.Inside.Wire modulator.dims)) → WithTally → WithTally
  | [], s => s
  | none :: l, s => runMoves a l (recordedKnock a s)
  | some w :: l, s => runMoves a l (aloneStep w s)

/-- The number of recorded knocks in a run. -/
def recordedIn : List (Option (APFMark.Inside.Wire modulator.dims)) → Nat
  | [] => 0
  | none :: l => recordedIn l + 1
  | some _ :: l => recordedIn l

/-- A recorder that reuses two records: it counts on them and comes round after four. -/
def countUp : Bool × Bool → Bool × Bool
  | (false, false) => (true, false)
  | (true, false) => (false, true)
  | (false, true) => (true, true)
  | (true, true) => (false, false)

/-- A recorded knock with the recorder that reuses its two records. -/
def recordedKnockReusing (a : Expr) (s : St modulator × (Bool × Bool)) :
    St modulator × (Bool × Bool) :=
  (knockIn a s.1, countUp s.2)

/-- The book of the modulator with its tally. Interface `false` is the modulator and `true` is the
recorder. Record `none` is the modulator's own, the side of its place; record `some k` is the record
numbered k that both keep. -/
def tallyParty : Bool → Option Nat → Prop
  | i, none => i = false
  | _, some _ => True

/-- The state of that book: the side of the modulator's place, and which records of the tally are
kept. -/
def bookOf (s : WithTally) : Option Nat → Bool
  | none => value (s.1.1 0)
  | some k => decide (k ∈ s.2)

end APFMark.Words
