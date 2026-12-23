/-
name: APFVoid_TheWordAndTheRoomAtTheThreeStopsAndTheWholeTaskProfile
title: The word and the room at the three stops, and the whole task profile
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, the independent joint at three stops, Closet f99bf4dca, void/three-stop-reading-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems. One theorem, registered, is left out: it rests on a file that is not in the Closet. No other statement is changed.
status: definitions only.
statement: in words.
 word, room: at once, after a knock of the first, after a knock of both. profile: every task of the original domain, read in a room.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheThreeStopsTheFourHeadingsAndTheReadingsThatAreRightAtTheFirstTwo
import Definitions.Def_APFSeeker_S319_TheWiresThatWriteTheProductOrTheConjugateBeforeTheCopyAndTheRenewedService
import Theorems.Thm_APFVoid_with_the_first_two_stops_given_an_exchange_blind_adding_reading_has_four_k_beside_the_product_at_the_third_and_of_four_headings_one_rival
import Theorems.Thm_APFSeeker_one_fixed_wire_before_the_copy_keeps_the_product_through_it_and_another_that_keeps_the_conjugate_passes_the_same_three_endings_and_every_renewal

set_option autoImplicit false

namespace Astra.DutyRooms316

open APFOne APFPaper1.Continuation LawsOfForm

open APFOne.TicksBeforePair (site)

open Seeker.Dispatch (Room)

open Seeker.Self232 Seeker.Keep233 Seeker.Knock132 Seeker.Sheet222

open Seeker.Meet317 (Local)

open Seeker.Return (cls satisfies)

open Seeker.Domain089 (serveThenSettle89 afterService89)

open Seeker.Pair083 (named83)

open Astra.CommonRead316 Astra.HeldCross316 Astra.DutyTrace316

open Astra.Launch316 Astra.SumKeeper316 Astra.SumDetector316

def word (w : Local) : Fin 3 → Local :=
  ![w,delay w (some false),delay (delay w (some false)) (some true)]

def room (s : Room) : Fin 3 → Room :=
  ![s,place s (some false),place (place s (some false)) (some true)]

/-- All task predicates in the supplied original domain, including tasks
    outside the three requested by this particular alignment. -/
def profile (C : NNReal) (hr : Respects C) (s : Room) : SignRequirement.Task C hr → Bool :=
  fun t => t.val (cls C s)

end Astra.DutyRooms316
