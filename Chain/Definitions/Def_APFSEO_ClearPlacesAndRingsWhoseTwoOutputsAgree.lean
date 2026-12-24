/-
name: APFSEO_ClearPlacesAndRingsWhoseTwoOutputsAgree
title: Clear places and rings whose two outputs agree
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What the rotating reference lets us ask" (Closet apf-seo/mobius-admission-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: clearSides, equalGates, bare. Read off the drawings.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheTwoSingleTurnsAsWiresOfTheOriginalPairAndTheirCharge
import Theorems.Thm_APFSEO_On_the_original_two_modulators_a_turn_of_one_ring_keeps_the_record_of_its_own_place_so_a_word_that_turns_both_pays_for_both_places

set_option autoImplicit false

namespace WireCheck

open APFPaper1.Continuation APFMark.Inside APFMark.Wired LawsOfForm

open APFBuilder.OccupantRebuilt APFSib.K1Experiments

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1Finish

open RingExperiment RawRotation

open APFMark.Words (keptFrag sidesOf step)

open APFSib.HeldRingWorld (place)

open APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

def clearSides (z : Mem) := ∀ i : Fin 2, sidesOf G z i = false

def equalGates (o : PairState) (i : Fin 2) := o (i,false) = o (i,true)

def bare (r : MarkRing) : MarkRing := ⟨(fun _ => Form.blank,r.1.2),r.2⟩

end WireCheck
