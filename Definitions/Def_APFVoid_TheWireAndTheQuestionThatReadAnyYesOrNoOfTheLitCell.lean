/-
name: APFVoid_TheWireAndTheQuestionThatReadAnyYesOrNoOfTheLitCell
title: The wire and the question that read any yes or no of the lit cell
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, the independent joint at three stops, Closet f99bf4dca, void/three-stop-reading-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems, a definition's "private" is dropped for that, and raised limits are taken out. No statement is changed.
status: definitions only.
statement: in words.
 askGate: the gate for a yes or no of the four cells. panel, ask: the wire that carries it, and the wire with one question after.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheLitHeadingCellOfTwoSignPairsAKnockOfEitherAndTheExchangeBlindKey
import Theorems.Thm_APFVoid_what_can_be_told_both_at_once_and_after_a_knock_from_an_exchange_blind_reading_is_a_label_of_the_four_products_and_the_two_cuts_give_the_array

set_option autoImplicit false

namespace Astra.CommonRead316

open LawsOfForm APFOne APFPaper1.Continuation

open Seeker.Dispatch (Room)

open Seeker.Self232 Seeker.Keep233 Seeker.Knock132

open Seeker.Meet317 (Local Lead see wireAt runAt)

open Astra.SumKeeper316 Astra.ExchangeMates316 Astra.KnockAfterKeeper316

/-- Combine whichever of the four one-hot lamps have a positive answer. -/
def askGate (f : Fin 4 → Bool) : Gate :=
  let off := xorGate (.pin 0) (.pin 0)
  let take (j : Fin 4) : Gate := if f j then .pin ⟨j.val,by omega⟩ else off
  xorGate (xorGate (take 0) (take 1)) (xorGate (take 2) (take 3))

def panel (f : Fin 4 → Bool) : Lead :=
  (fun _ => .cross .blank, fun _ => (askGate f).expr)

def ask (f : Fin 4 → Bool) : Local := (wireAt (panel f)).append (Astra.RawCrossed316.query 0)

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

end Astra.CommonRead316
