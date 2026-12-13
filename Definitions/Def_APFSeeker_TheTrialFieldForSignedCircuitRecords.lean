/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 140
name: APFSeeker_TheTrialFieldForSignedCircuitRecords
title: Trial field in the signed circuit records
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 140, TrialField140.lean and its original source and build records.
statement: Vary just the first way's link table. The entire original room is retained.
-/
import Theorems.Thm_APFSeeker_the_held_grid_statements_for_held_ring_and_original_service
import Theorems.Thm_APFSeeker_two_closed_link_fields_with_one_turn_sense_disagree_on_unique_square_incidence
import Theorems.Thm_APFOne_in_the_quarter_turn_one_world_a_way_turned_place_by_place_with_its_links_carries_every_word_at_even_links_it_is_the_one_world_and_the_sign_is_its_even_case

set_option autoImplicit false

open APFOne APFOne.Quarter APFPaper1.Continuation

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Domain089 (afterService89)

open Seeker.Pair083 (named83)

open Seeker.Incidence139 APFOne.TubesInSpace

namespace Seeker.TrialField140

/-- Vary just the first way's link table. The entire original room is retained. -/
def setFirst {g : Ctx} (L : LinksQ) (x : StQ g) : StQ g :=
  ((x.1.1, (L, x.1.2.2)), x.2)

def liftRoom {g : Ctx} (L : LinksQ) (x : St g) : StQ g := setFirst L (evenQO x)

def skipsFirst : {g h : Ctx} → Fr g h → Bool
  | _, _, .grid _ (.tick1 _) => false
  | _, _, _ => true

def noFirst : {g h : Ctx} → Word Fr g h → Bool
  | _, _, .nil _ => true
  | _, _, .cons f w => skipsFirst f && noFirst w

end Seeker.TrialField140
