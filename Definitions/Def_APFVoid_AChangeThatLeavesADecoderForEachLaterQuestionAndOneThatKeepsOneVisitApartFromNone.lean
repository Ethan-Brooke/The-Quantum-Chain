/-
name: APFVoid_AChangeThatLeavesADecoderForEachLaterQuestionAndOneThatKeepsOneVisitApartFromNone
title: A change that leaves a decoder for each later question, and one that keeps one visit apart from none
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 046, one encounter, a vacant visit and the empty history on 096 (Closet void/primitive-096), 23 December 2026, 17:59. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: asks, apart. At a given length.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_WhatAChangeDoesToNoughtAndToOneMoreVisit
import Definitions.Def_APFVoid_AChangeThatBringsOneVisitMadeUpWithVacantOnesToTheReadingOfAFilledPairInAHistory
import Theorems.Thm_APFVoid_If_a_change_of_words_of_one_length_can_still_be_read_after_two_parts_have_merged_then_it_is_affine_and_if_it_keeps_one_apart_from_nought_it_is_nothing_or_the_turn_over
import Theorems.Thm_APFVoid_A_history_of_visits_that_passes_the_three_reversal_noughts_gives_the_fourth_exactly_when_its_filled_pair_alone_reads_as_one_visit_made_up_with_vacant_ones

set_option autoImplicit false

noncomputable section

namespace Astra.After046

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W)

open FourChecks096 (Trace Site a b c d allOnce)

open TwoInputs096 (Phase answer)

open JointReading096 (Family finalRoom measured unit)

open Diagonal096 (slots finished stage line)

open LiveRounds096 (three four visits block)

open Line096 (Line Try Pass stop obs arm pair enabled permits)

open LineWire096 (tab finish)

open JointFlight096 (Slot)

open JointReading096 (grid)

open Written096 (markedHere)

open Selected096 (Cut)

open Complete096 (input)

open SameStop096 (Ends)

open Lone096 (Tap Tape cell done val)

open Lone096.Tap

open Balance046 (same exactSame together stretch value rev opposite)

open ReturnPass096 (blank)

open Compare046 (afterMerge sizes)

open RoundVoid096 (reversals check)

open Isolated046 (supplies)

/-- Each terminal test may have its own decoder. This asks for one
    original question independent of the hidden way of dividing the total. -/
def asks (m : ℕ) (F : Tape → Tape) :=
  ∀ {g : Ctx} (u : Word Fr gTwo g), ∃ (j : Ctx) (v : Word Fr gTwo j),
    ∀ p q : Tape, p.length=m → q.length=m →
      (InClass 2 gTwo source ⟨g,(done (F p++F q)).append u⟩ ↔
        InClass 2 gTwo source ⟨j,(done (p++q)).append v⟩)

def apart (m : ℕ) (F : Tape → Tape) :=
  ¬same (F (stretch m 1)) (F (stretch m 0))

end Astra.After046
