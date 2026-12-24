/-
name: APFSEO_TwoRawRingsAndThePhaseOfOneAgainstTheOther
title: Two raw rings and the phase of one against the other
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "A reference carried by the raw form" (Closet apf-seo/mobius-raw-rotation-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: PairState, Rel, relative, agree, opposed, plusQ, minusQ, mirror, representative. The relative reading has two bits.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheCrossingAsFiveOrdinaryHolds
import Theorems.Thm_APFSEO_The_crossing_is_an_exchange_and_two_single_turns_of_each_ring_every_part_of_a_run_is_itself_run_from_the_seat_with_an_empty_book_and_the_scores_are_as_before

set_option autoImplicit false

namespace RawRotation

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1FromTheTable APFSib.K1Experiments

open RingExperiment MobiusStudy TwoRingStudy Complex

/-- Exactly two physical rings. Their one relative phase has two listed bits. -/
abbrev PairState := Outs 2

abbrev Rel := Outs 1

def relative (o : PairState) : Rel := readAgainst o

def agree : Rel := fun _ => false

def opposed : Rel := fun _ => true

def plusQ : Rel := cknock agree

def minusQ : Rel := cknock opposed

def mirror (v : Rel) : Rel := fun p => v (0,!p.2)

noncomputable def representative (q : Rel) : Ket := decode (1,phases q 0)

end RawRotation
