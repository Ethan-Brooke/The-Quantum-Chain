/-
name: APFVoid_TheReceiverOf316AsTwoStagesAndTheEndsOfItsThreeLeaves
title: The receiver of 316 as two stages, and the ends of its three leaves
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the working record of the occupant, saturation and K1 studies of 20 and 21 December 2026, Closet void/occupant-foundation-history, filed on main 23 December (message 033); research, carried under record 196.
 Definitions are placed apart from theorems, and "private" is dropped where that needs it. No statement is changed.
status: definitions only.
statement: in words.
 receiver, rightRoom: the room at the second stop, and after its second test. label, word, endpoint: the three leaves, their words and their ends. laterEffect: a later reading pulled back through a tree.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TheFragmentsLabelledTreesEachLeafAnOutcomeOutOfKTheYesNoTreeOfAnOutcomeAndTheFragmentWhoseMeasurementsTheyAre
import Definitions.Def_APFSeeker_S316_ThreeEndingsOfAFixedFamilyAndTheExchangeAndCopyThatMergesTwoOfThem
import Theorems.Thm_APFSeeker_one_ending_kept_and_two_merged_by_a_fixed_exchange_and_copy_on_one_paid_history_with_every_later_answer_of_the_kept_one_the_same

set_option autoImplicit false

namespace Astra.Instrument316

open Matrix APFOne APFPaper1.Continuation

open Seeker.Dispatch (Room)

open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132

open Seeker.Prediction312 Seeker.Odds313 Seeker.Refine314 Seeker.Serial315 Seeker.Certain316

open Seeker.Reuse116 (remaining)

open Seeker.Families090 (cellTest90)

open APFSib.TheFarEndAtTheEnds APFSib.TheFarEndOnTallies APFSib.K2Readout

open APFSib.Fragment APFSib.Measure Astra.RecordRefinement316 Astra.Apparatus316

abbrev receiver (s : Room) := atControl (after 0 s) 3

abbrev rightRoom (s : Room) := landed s 2 (receiver s)

def label : Fin 3 → Ending := ![.kept,.oneKnock,.threeKnocks]

def word (s : Room) : Fin 3 → Offer :=
  ![leftNext s,(rightNext s).append (leftFirst s),(rightNext s).append (rightFirst s)]

def endpoint (s z : Room) : Fin 3 → Room :=
  ![landed (opposite s) 0 z, landed (opposite (after 0 s)) 1 (landed s 2 z),
    landed (after 0 s) 3 (landed s 2 z)]

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}

/-- Pull a later room-dependent test back through the *same* labelled tree, selecting one label. -/
noncomputable def laterEffect {A : Room → Type} {sem : ∀ z, A z → Inst Room} {k : ℕ}
    (i : Fin k) (F : Room → Mx 2) : {z : Room} → LTree A sem k z → Mx 2
  | _, .leaf z j => if j = i then F z else 0
  | _, .step z a child =>
    ∑ j, ((sem z a).K j)ᴴ * laterEffect i F (child j) * (sem z a).K j

end Astra.Instrument316
