/-
name: APFVoid_FourPacketsBesideTheReferenceAndAFieldTurnedAsAWhole
title: Four packets beside the reference, and a field turned as a whole
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the four-port merge, Closet void/four-port-merge-096, 23 December 2026, message 033; research, carried under record 196. Definitions are placed apart from theorems, a definition's "private" is dropped for that,
 and raised limits are taken out. No statement is changed.
status: definitions only.
statement: in words.
 lineup: four packets beside the reference. spun: a field turned as a whole by so many quarters.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_FourPacketsAtFourPlacesOnTheGridTheWordThatMergesThemAndTheQuestionAfterIt
import Definitions.Def_APFVoid_ACommandAListOfThemAndItsRunOnAField
import Theorems.Thm_APFVoid_four_packets_at_four_places_are_merged_by_one_fixed_paid_word_into_a_room_that_keeps_their_sum_alone_and_no_one_word_can_prepare_two_different_choices
import Theorems.Thm_APFVoid_if_the_isolated_reference_passes_seven_readings_every_command_that_moved_the_field_was_a_turn_so_the_second_port_stays_empty

set_option autoImplicit false

noncomputable section

namespace Astra.FourPortSource

open APFPaper6 APFPaper6.TurnRule3 APFPaper1.Continuation APFOne APFSib.Links

open TwoWaysGrid (JField zeroJ onlyAtJ)

open TicksBeforePair (site)

open SpatialEndpoint093 (Reference twoBack)

open FourPortMerge (inputs load port inRoom independent)

open FixedReference093 (home)

abbrev lineup (a b c d : GaussianInt) := load (inputs a b c d)

def spun (n : ZMod 4) (F : JField) : JField := turnJointAt (fun _ _ => n) F

end Astra.FourPortSource
