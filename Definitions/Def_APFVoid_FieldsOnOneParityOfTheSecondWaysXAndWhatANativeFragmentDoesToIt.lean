/-
name: APFVoid_FieldsOnOneParityOfTheSecondWaysXAndWhatANativeFragmentDoesToIt
title: Fields on one parity of the second way's x, and what a native fragment does to it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: definitions only.
statement: in words.
 1. parity, supported: the class. shift, swapFor: which fragments change the parity.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheWritersFirstWriteAfterTheCommonFlightTheInletsPacketTheNativePreparationFromTheTwoModulatorsAndTheRawScoreFromSeekersTree
import Definitions.Def_APFVoid_TheSignalPacketOfWriter093InARoomByItself
import Theorems.Thm_APFVoid_the_reference_and_the_signal_can_be_followed_apart_through_the_actual_word_and_add_to_the_field_reached

set_option autoImplicit false

namespace Astra.EmitterParity093

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open TwoWaysGrid (JField zeroJ tickFirst tickSecond)

open TicksBeforePair (site)

open Seeker.Ports093 (port93)

open APFOne.Seeker.IndependentInlet (emit rowPackets lowB highB)

open FieldContinuation (terminal)

def parity (odd : Bool) : ℤ := if odd then 1 else 0

def supported (odd : Bool) (F : JField) :=
  ∀ p q, q.x % 2 ≠ parity odd → F p q = zeroJ

def shift (k : Fin 3) (b : Bool) := if k=0 then !b else b

def swapFor : {g h : Ctx} → Fr g h → Bool → Bool
  | _,_,.grid _ (.tick2 c), b => shift (c.2+1) b
  | _,_,_, b => b

end Astra.EmitterParity093
