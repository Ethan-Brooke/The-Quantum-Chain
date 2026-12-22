/-
name: APFVoid_TheSignMadeOfThreeSignsTheTwoWiresThatReturnItAndTheWordForTheThird
title: The sign made of three signs, the two wires that return it, and the word for the third
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet 899029b9f, 10370df33 and 6286b42a1, astra/01a27746/join_deletion_235, 22 December 2026; research, carried under record 196, after the
 author's word to the builder of 10:22, "Add voids work". Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. mix, triple: two signs compared bit by bit, turned over or not, and the sign made of three.
 2. bit, draw, wire, command, cut: the wire that draws it into the held form, its word, and what it leaves. Stamp: a room that holds a given sign so.
 3. pulses, last: the knocks for the third setting, and all that follows the first pair.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheSameFutureTheFixedWordThatErasesAPairAndTheWordThatOffersOneBesideASpectator
import Theorems.Thm_APFVoid_on_the_paid_receiver_of_235_one_fixed_word_erases_a_pair_of_settings_beside_a_held_spectator_exactly_when_the_two_are_opposite

set_option autoImplicit false

namespace Astra.ParityTriple235

open LawsOfForm APFPaper1.Continuation APFOne APFOne.TurnWriter

open Seeker Seeker.Knock132 Seeker.Self232 Seeker.Keep233 Seeker.Hand234 Seeker.Join235

open Seeker.Dispatch (Room keys)

open APFOne.OccupiedFlight (charge)

open APFMark.Inside (Wire twoModulators runWire)

open Astra.JoinDeletion235

open Seeker.Domain089 (context89 serveThenSettle89 afterService89)

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Pair083 (named83)

variable {C : NNReal} {hr : Respects C} {x s t : Room} {w v : Offer}

def mix (flip : Bool) (a b : Signs) : Signs :=
  (Bool.xor flip (Bool.xor a.1 b.1),Bool.xor flip (Bool.xor a.2 b.2))

def triple (a b c : Signs) := mix true c (mix false a b)

/-- The wire draws the two parity bits into the original held stencil. -/
def bit (flip : Bool) (i j : Nat) : Expr :=
  let x := selectE (.var i) (.cross (.var j)) (.var j)
  if flip then .cross x else x

def draw (flip : Bool) (f : Signs → Bool) : Expr :=
  let row := fun a => selectE (bit flip 10 19) (literal (f (a,true))) (literal (f (a,false)))
  selectE (bit flip 6 15) (row true) (row false)

def wire (flip : Bool) : Wire twoModulators.dims :=
  (fun _ => .cross .blank, fun i => draw flip (fun u => cell u i))

def command (flip : Bool) : Offer := Word.single (.marks (0,0) (.wire twoModulators (wire flip)))

def cut (flip : Bool) (s : Room) : Room := (s.1,runWire twoModulators.dims (wire flip) s.2)

def Stamp (s : Room) (a : Signs) := drawn s ∧ ∀ i, value (s.2.2 i) = cell a i

def pulses : Nat → Offer
  | 0 => .nil _
  | n+1 => (pulses n).append (nativeWord 0)

/-- Once the first pair is stored, the entire suffix depends on c alone. -/
def last (c : Signs) := (pulses (turns c)).append (command true)

end Astra.ParityTriple235
