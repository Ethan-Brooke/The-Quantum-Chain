/-
name: APFVoid_TheTwoFirstPairsForEachRecorderAndTheTestOfCell17
title: The two first pairs for each recorder, and the test of cell 17
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet 899029b9f, 10370df33 and 6286b42a1, astra/01a27746/join_deletion_235, 22 December 2026; research, carried under record 196, after the
 author's word to the builder of 10:22, "Add voids work". Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. A, B, firstPair, secondPair, positive: a sign and its quarter turn; the two pairs for each recorder; and the sign the second leaves.
 2. ask17, cell17: the test of cell 17, and that it is allowed after a word.
 3. before, atInput, preSigns, record: the extra knock of the second bank, or none, and then the recorder.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheSameFutureTheFixedWordThatErasesAPairAndTheWordThatOffersOneBesideASpectator
import Theorems.Thm_APFVoid_on_the_paid_receiver_of_235_one_fixed_word_erases_a_pair_of_settings_beside_a_held_spectator_exactly_when_the_two_are_opposite

set_option autoImplicit false

namespace Astra.ThirdLiar235

open LawsOfForm APFPaper1.Continuation APFOne APFOne.TurnWriter

open APFOne.OccupiedFlight (charge)

open Seeker

open Seeker.Dispatch (Room keys)

open Seeker.Knock132 Seeker.Self232 Seeker.Keep233 Seeker.Hand234 Seeker.Join235

open Astra.JoinDeletion235

open Seeker.Families090 (cellTest90 cellTestRuns90 cellTestKeys90)

open Seeker.Domain089 (serveThenSettle89 afterService89)

open Seeker.Pair083 (named83)

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}

abbrev A := origin

abbrev B := spin origin

def firstPair (rel : Bool) : Signs × Signs :=
  if rel then (B,negSign A) else (A,negSign A)

def secondPair (rel : Bool) : Signs × Signs := if rel then (A,B) else (B,B)

def positive (rel : Bool) := if rel then A else B

def ask17 : Offer := cellTest90 17

def cell17 (C : NNReal) (x : Room) (v : Offer) :=
  InClass C gTwo x ⟨gTwo,v.append ask17⟩

/-- Optionally apply the fixed 235 cancellation calibration to the relative
    recorder. All comparisons are made after the first pair is stored. -/
def before (turn : Bool) (w : Offer) := if turn then w.append (nativeWord 1) else w

def atInput (turn : Bool) (s : Room) := if turn then after 1 s else s

def preSigns (turn : Bool) (p : Signs × Signs) : Signs × Signs :=
  (p.1, if turn then spin p.2 else p.2)

def record (rel turn : Bool) (w : Offer) := (before turn w).append (recorder rel)

end Astra.ThirdLiar235
