/-
name: APFSEO_WhatEveryFreeWordKeeps
title: What every free word keeps
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What can stay true while the rings keep turning?" (Closet apf-seo/mobius-reentry-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: justData, actOnce, keptAgainstAll. And one guarded wire as a word.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_AWireThatActsOnlyWhenBothListedCellsAreDrawn
import Theorems.Thm_APFSEO_With_both_listed_cells_drawn_a_wire_that_asks_them_first_turns_the_pair_together_any_number_of_times_with_no_new_charge_and_the_cells_as_they_were

set_option autoImplicit false

namespace ReentryStudy

open APFPaper1.Continuation APFMark.Inside LawsOfForm

open APFBuilder.OccupantRebuilt APFSib.HeldRingWorld

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1Finish

open APFPaper1.RecordOccupant APFB06.ByTheTie

open RingExperiment RawRotation WireCheck

def justData (z : Mem) := runWire G.dims (gate knockSecondWire) z

def actOnce (v : Wire2) : W := .cons (.wire G (gate v)) (.nil G)

def keptAgainstAll (f : PairState → Bool) : Prop :=
  ∀ (z u : Mem) (o q : PairState) (v : W),
    lit z = true → tracks z o → tracks u q → u.1 = z.1 →
    Executes APFMark.Words.step v z u → charge v = ∅ → f q = f o

end ReentryStudy
