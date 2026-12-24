/-
name: APFVoid_TheDeliveryAtOnceOrAfterAKnockAndWhatAFixedFinalWordCanTellThere
title: The delivery at once or after a knock, and what a fixed final word can tell there
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, the independent joint at three stops, Closet f99bf4dca, void/three-stop-reading-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems, a definition's "private" is dropped for that, and raised limits are taken out. No statement is changed.
status: definitions only.
statement: in words.
 signs: the two sign pairs of a room. advance, delay, place: nothing, or one knock of a named member, on the setting, the word and the room. deliver: the kept delivery after it.
 readable: some fixed word tells a yes or no of the setting on every booked paid preparation.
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

open Seeker.Self232 Seeker.Keep233 Seeker.Sheet222 Seeker.Knock132

open Seeker.Meet317 (Local raw)

open Astra.SumKeeper316 Astra.ExchangeMates316 Astra.KnockAfterKeeper316

def signs (s : Room) : Setting := (signAt s 0,signAt s 1)

def advance : Option Bool → Setting → Setting
  | none => id
  | some i => move i

def delay (w : Local) : Option Bool → Local
  | none => w
  | some i => w.append (nativeWord (if i then 1 else 0))

def place (s : Room) : Option Bool → Room
  | none => s
  | some i => after (if i then 1 else 0) s

def deliver (w : Local) (d : Option Bool) := watched true (delay w d)

variable {C : NNReal} {hr : Respects C} {x t u : Room} {w v : Local}

/-- A fixed terminal word, allowed to depend on the observation time. It must
    give the same intended answer on all booked paid preparations on this launch. -/
def readable (C : NNReal) (hr : Respects C) (x : Room) (d : Option Bool) (F : Setting → Bool) :=
  ∃ (k : Ctx) (test : Word Fr gTwo k), ∀ {w : Local} {s : Room},
    paid C hr x w s → booked s →
    (InClass C gTwo x ⟨k,(deliver w d).append test⟩ ↔ F (signs s) = true)

end Astra.CommonRead316
