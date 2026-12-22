/-
name: APFVoid_AQuarterTurnBackOnTheFourSignsAndTheFourSignsCountedAroundFive
title: A quarter turn back on the four signs, and the four signs counted around five
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet 899029b9f, 10370df33 and 6286b42a1, astra/01a27746/join_deletion_235, 22 December 2026; research, carried under record 196, after the
 author's word to the builder of 10:22, "Add voids work". Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. back: the quarter turn back. 2. residue: the four signs as 1, 2, 4 and 3 around five.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheSameFutureTheFixedWordThatErasesAPairAndTheWordThatOffersOneBesideASpectator
import Theorems.Thm_APFVoid_on_the_paid_receiver_of_235_one_fixed_word_erases_a_pair_of_settings_beside_a_held_spectator_exactly_when_the_two_are_opposite

set_option autoImplicit false

namespace Astra.FifthPairRecord

open Seeker.Keep233 Seeker.Join235 Astra.JoinDeletion235

def back (a : Signs) : Signs := (a.2,!a.1)

/-- Sharp abstract example. The four singleton values rotate by doubling
    modulo five and a neutral family has residue zero. -/
def residue : Signs → Fin 5
  | (false,false) => 1
  | (true,false) => 2
  | (true,true) => 4
  | (false,true) => 3

end Astra.FifthPairRecord
