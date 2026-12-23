/-
name: APFVoid_TheSameFutureTheFixedWordThatErasesAPairAndTheWordThatOffersOneBesideASpectator
title: The same future, the fixed word that erases a pair, and the word that offers one beside a spectator
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet 3ff6f435c, astra/01a27746/join_deletion_235, 22 December 2026, on the author's word to the builder of 10:22, "Add voids work"; research,
 carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. sameFuture: two words after which the same continuations are allowed.
 2. negSign, raw: the reverse of a sign, and its Gaussian number.
 3. cancelWord, output, answer: one knock of the second bank and then the relative recorder; what it leaves; and the sign it returns.
 4. turns, advance, advanceWord: how many knocks make a setting, and the states and words of those knocks.
 5. withPair, pairEnd, returned: the word that offers a pair beside a spectator, what it leaves, and the sign it returns.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_two_groupings_keep_the_original_service_as_a_literal_prefix_of_all_four_histories
import Theorems.Thm_APFOccupant_a_held_rings_own_distinctions_are_two_its_four_held_states_are_told_apart_by_marks_3_and_7_and_by_no_one_mark

set_option autoImplicit false

namespace Astra.JoinDeletion235

open LawsOfForm APFPaper1.Continuation APFOne APFOne.TurnWriter

open Seeker

open Seeker.Dispatch (Room)

open Seeker.Knock132 Seeker.Self232 Seeker.Keep233 Seeker.Hand234 Seeker.Join235

open Seeker.Domain089 (context89 serveThenSettle89 afterService89)

open Seeker.Pair083 (named83)

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

abbrev Offer := Word Fr gTwo gTwo

variable {C : NNReal} {hr : Respects C} {x s t : Room} {w v : Offer}

def sameFuture (C : NNReal) (x : Room) (v w : Offer) : Prop :=
  ∀ (k : Ctx) (u : Word Fr gTwo k),
    InClass C gTwo x ⟨k,v.append u⟩ ↔ InClass C gTwo x ⟨k,w.append u⟩

def negSign (a : Signs) : Signs := (!a.1,!a.2)

def raw (a : Signs) : GaussianInt := ⟨APFMark.Inside.signZ a.1, APFMark.Inside.signZ a.2⟩

/-- One forward knock on bank 1, followed by 235's unchanged relative recorder. -/
def cancelWord : Offer := (nativeWord 1).append (recorder true)

def output (s : Room) := finish true (after 1 s)

def answer (a b : Signs) := again true a (spin b)

/-- Counts here schedule native input knocks. They do not dispatch on an answer. -/
def turns : Signs → Nat
  | (false,false) => 0
  | (true,false) => 1
  | (true,true) => 2
  | (false,true) => 3

def advance (z : Room) (j : Fin 2) (n : Nat) := (after j)^[n] z

def advanceWord (v : Offer) (j : Fin 2) : Nat → Offer
  | 0 => v
  | n+1 => (advanceWord v j n).append (nativeWord j)

/-- Slot one holds the spectator at the initial cut. Move it into the first
    slot, give it the first pulse sequence, and send the second to the spare. -/
def withPair (w : Offer) (a b : Signs) : Offer :=
  (advanceWord (advanceWord (w.append exchange) 0 (turns a)) 1 (turns b)).append cancelWord

def pairEnd (s : Room) (a b : Signs) : Room :=
  output (advance (advance (swapped s) 0 (turns a)) 1 (turns b))

def returned (spectator a b : Signs) : Signs :=
  answer (spin^[turns a] spectator) (spin^[turns b] origin)

end Astra.JoinDeletion235
