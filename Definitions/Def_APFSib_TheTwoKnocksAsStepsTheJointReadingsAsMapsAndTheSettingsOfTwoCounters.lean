/-
name: APFSib_TheTwoKnocksAsStepsTheJointReadingsAsMapsAndTheSettingsOfTwoCounters
title: The two knocks as steps, the joint readings as maps, and the settings of two counters
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research, the packets of 21 December (MSG Sib 641 to 651), 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. knock: the two members' knocks as steps of a raw block. conjHom, prodHom: the two readings as maps that add.
 2. Setting, advance: two four-step counters, and one step of either.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_minimal_predictor_is_unique_and_on_a_ring_with_local_turns_its_causal_states_are_the_strings_with_every_member_raw
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Definitions.Def_APFBuilder_OneRawBlockOfTwoMembersTheTwoKnocksTheTwoReadingsAndAJointOntoOnePlane
import Definitions.Def_APFSib_AJointOnWhichBothKnocksTurnBackward
import Theorems.Thm_APFBuilder_a_joint_of_one_raw_block_read_onto_one_plane_takes_the_two_knocks_as_one_turn_or_as_opposite_turns_and_is_the_product_or_the_conjugate
import Theorems.Thm_APFSib_one_sense_at_the_joint_reads_exactly_the_products_and_leaves_the_hand_open_and_forward_knocks_fix_it

set_option autoImplicit false

namespace APFSib.PredictorAt21Dec

open APFSib.Predictor

open Builder.Orient572 Sib.Orient641

/-- The two members' knocks, as the steps of one raw block. -/
def knock : Bool → Raw → Raw
  | false => knock1
  | true => knock2

/-- The conjugate reading as an additive map. -/
def conjHom : Raw →+ Plane :=
  AddMonoidHom.mk' conjR (by
    rintro ⟨x0, x1, x2, x3⟩ ⟨y0, y1, y2, y3⟩
    simp only [conjR, Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> ring)

/-- The joint read as the product, as an additive map. -/
def prodHom : Raw →+ Plane :=
  AddMonoidHom.mk' prodR (by
    rintro ⟨x0, x1, x2, x3⟩ ⟨y0, y1, y2, y3⟩
    simp only [prodR, Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> ring)

/-- The settings of two four-step counters. -/
abbrev Setting := ZMod 4 × ZMod 4

/-- A advances the first counter, B the second. -/
def advance : Bool → Setting → Setting
  | false, x => x + (1, 0)
  | true, x => x + (0, 1)

end APFSib.PredictorAt21Dec
