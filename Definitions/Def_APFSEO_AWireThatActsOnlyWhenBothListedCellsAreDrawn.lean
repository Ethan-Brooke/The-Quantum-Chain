/-
name: APFSEO_AWireThatActsOnlyWhenBothListedCellsAreDrawn
title: A wire that acts only when both listed cells are drawn
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What can stay true while the rings keep turning?" (Closet apf-seo/mobius-reentry-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: lit, gate, bothWire, tick, nextState, path. Any wire can be guarded so.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_AnyNumberOfCommonTurnsAsOneWord
import Theorems.Thm_APFSEO_After_a_drive_has_been_read_the_pair_can_turn_together_any_number_of_times_at_two_units_in_all_and_no_word_does_even_one_such_turn_from_clear_places_for_less
import Theorems.Thm_APFSEO_A_yes_or_no_question_of_two_rings_is_kept_by_every_common_turn_exactly_when_it_asks_of_their_relative_phase_and_the_half_and_half_stages_are_those_where_the_drives_differ

set_option autoImplicit false

namespace ReentryStudy

open APFPaper1.Continuation APFMark.Inside LawsOfForm

open APFBuilder.OccupantRebuilt APFSib.HeldRingWorld

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1Finish

open APFPaper1.RecordOccupant APFB06.ByTheTie

open RingExperiment RawRotation WireCheck

/-- Both listed cells are marked. This is a predicate on the actual drawings.
    It does not assert that any named service has taken place. -/
def lit (z : Mem) : Bool := value (z.1 0) && value (z.1 1)

def gate (v : Wire2) : Wire2 :=
  (fun i => .var i.val,fun j =>
    branch (.var 0) fun a => branch (.var 1) fun b =>
      if a && b then v.2 j else .var (2 + j.val))

def bothWire : Wire2 := thenWire G.dims knockFirstWire knockSecondWire

def tick : APFMark.Words.Fr G G := .wire G (gate bothWire)

def nextState (z : Mem) : Mem := runWire G.dims (gate bothWire) z

def path : ℕ → W
  | 0 => .nil G
  | n+1 => .cons tick (path n)

end ReentryStudy
