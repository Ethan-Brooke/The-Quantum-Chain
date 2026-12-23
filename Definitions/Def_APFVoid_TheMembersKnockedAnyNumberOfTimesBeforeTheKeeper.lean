/-
name: APFVoid_TheMembersKnockedAnyNumberOfTimesBeforeTheKeeper
title: The members knocked any number of times before the keeper
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, when a half turn of the original joint has a step of its own, Closet 77e41074e, void/knock-after-keeper-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 knocks, states: one member knocked n times, as a history and as a room. early, reached: the first knocked r times and the second s times.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFVoid_KnocksOfTheTwoMembersCountedByFourAndTheWiresThatDoThemOnTheKeptCells
import Theorems.Thm_APFVoid_one_fixed_wire_on_the_kept_cells_does_any_knocks_of_the_two_members_on_the_headings_and_beside_the_kept_sign_only_counts_of_one_parity

set_option autoImplicit false

namespace Astra.KnockAfterKeeper316

open LawsOfForm APFOne APFPaper1.Continuation

open Seeker.Dispatch (Room)

open Seeker.Self232 Seeker.Keep233 Seeker.Knock132 Seeker.Sheet222

open Seeker.Meet317 (Local Lead see wireAt runAt)

open Astra.ExchangeMates316 Astra.SumDetector316 Astra.SumKeeper316

def knocks (i : Fin 2) (w : Local) : ℕ → Local
  | 0 => w
  | n+1 => (knocks i w n).append (nativeWord i)

def states (i : Fin 2) (s : Room) : ℕ → Room
  | 0 => s
  | n+1 => after i (states i s n)

variable {C : NNReal} {hr : Respects C} {x z : Room} {w : Local}

def early (w : Local) (r s : Count) := knocks 1 (knocks 0 w r.val) s.val

def reached (z : Room) (r s : Count) := states 1 (states 0 z r.val) s.val

end Astra.KnockAfterKeeper316
