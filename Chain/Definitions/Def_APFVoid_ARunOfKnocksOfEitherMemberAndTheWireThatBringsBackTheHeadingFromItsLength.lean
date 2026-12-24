/-
name: APFVoid_ARunOfKnocksOfEitherMemberAndTheWireThatBringsBackTheHeadingFromItsLength
title: A run of knocks of either member, and the wire that brings back the heading from its length
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, the independent joint at three stops, Closet f99bf4dca, void/three-stop-reading-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems, a definition's "private" is dropped for that, and raised limits are taken out. No statement is changed.
status: definitions only.
statement: in words.
 travel, arrive: the word and the room after a run of knocks. slot: which heading a cell shows. restore: the wire for a run of a given length.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFVoid_what_fixed_words_can_tell_at_both_delivery_times_is_exactly_the_yes_or_no_questions_of_the_four_products_on_both_original_launches

set_option autoImplicit false

namespace Astra.CommonRead316

open LawsOfForm APFOne APFPaper1.Continuation

open Seeker.Dispatch (Room)

open Seeker.Self232 Seeker.Keep233 Seeker.Knock132

open Seeker.Meet317 (Local Lead wireAt runAt see)

open Astra.SumKeeper316 Astra.ExchangeMates316 Astra.KnockAfterKeeper316

def travel (w : Local) : List Bool → Local
  | [] => w
  | i :: rest => travel (delay w (some i)) rest

def arrive (s : Room) : List Bool → Room
  | [] => s
  | i :: rest => arrive (place s (some i)) rest

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

def slot (j : Fin 18) : Fin 4 := ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩

/-- The same wire for every sequence of the same length, irrespective of
    which member takes which turn. Its four output lamps encode the initial heading. -/
def restore (n : ℕ) : Lead := (fun _ => .cross .blank, fun j =>
  (askGate fun h => decide ((prev^[n]) h = slot j)).expr)

end Astra.CommonRead316
