/-
name: APFVoid_ARoomWithItsFieldDoubledAndTheSmallestStartOfAnEvenTotal
title: A room with its field doubled and the smallest start of an even total
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 035, one ring calibrates the two-ring sum (Closet void/one-ring-unit-096), 23 December 2026, 13:17; research, carried under record 196. Definitions are placed apart from theorems, and raised limits are taken out. No statement
 is changed.
status: definitions only.
statement: in words.
 Defined here: timesTwo, primitive. The marks are as they were.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_FivePortsWithTheirLapsOutAndBack
import Definitions.Def_APFVoid_TheSignalPacketOfWriter093InARoomByItself
import Theorems.Thm_APFVoid_On_096_one_packet_by_one_of_five_ports_comes_home_as_sixteen_times_a_total_from_minus_two_to_two_beside_one_reference_and_through_the_original_merge_as_sixty_four_times_it
import Theorems.Thm_APFVoid_the_reference_and_the_signal_can_be_followed_apart_through_the_actual_word_and_add_to_the_field_reached

set_option autoImplicit false

noncomputable section

namespace Astra.UnitScale096

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open TwoWaysGrid (onlyAtJ zeroJ JField)

open WriterBoundary (addField)

open TicksBeforePair (site)

open FieldContinuation (terminal)

open UnitReturn096 (returned inlet value)

open Seeker.Dispatch (Room)

def timesTwo {g : Ctx} (x : St g) : St g := ((x.1.1,addField x.1.2 x.1.2),x.2)

def primitive (k : Fin 5) : Room := (((returned k).1.1,onlyAtJ site site
    (⟨0,value k/2,0,0⟩,⟨-1,0,0,0⟩)),(returned k).2)

end Astra.UnitScale096
