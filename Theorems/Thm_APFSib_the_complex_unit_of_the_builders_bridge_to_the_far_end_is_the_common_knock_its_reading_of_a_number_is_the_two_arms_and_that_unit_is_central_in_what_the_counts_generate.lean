/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_the_complex_unit_of_the_builders_bridge_to_the_far_end_is_the_common_knock_its_reading_of_a_number_is_the_two_arms_and_that_unit_is_central_in_what_the_counts_generate
title: The join between the chain of today and the builder's bridge to the far end
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder's bridge of 28 November makes one way at a place into Paper 5's fragment and shows it meets
 the far end's sound target on a carrier of rank two. His assembly, from the mark to the far end as ruled for
 the one world, rests on it. The bridge reads a number as two complex numbers, and its complex unit is put in by
 that reading: the turn in place by the grid's unit is multiplying by the complex unit (his cpart_iTurn).
status: PROVED as stated, each theorem on the hypotheses it names. Built at this seat with no message. Nothing
 is derived from the inputs.
statement: in words. 1. The bridge's reading of a number is this seat's two arms, each arm read as one complex
 number. 2. Multiplying by the complex unit in the bridge's reading is the turn in place by the grid's unit, and
 that turn is the common knock of the two arms. 3. So the complex unit the bridge reads with is the element that
 today's chain shows to be a central square root of minus one of the algebra the counts generate.
note: What this is not. It does not make the bridge's or the assembly's theorems rest on today's chain: they are
 proved with the complex unit in their reading. It says that unit is the one the counts single out. No lane. No
 claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No
 claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFBridge_one_way_at_a_place_through_any_links_meets_Paper_5s_sound_target_items_i_to_iv_on_a_carrier_of_rank_two_and_one_rank_serves_every_place
import Theorems.Thm_APFSib_the_librarys_number_at_a_place_is_an_instance_of_the_chain_joined_and_where_the_knock_of_one_arm_is_a_process_the_counts_alone_generate_the_central_square_root_of_minus_one

set_option autoImplicit false

namespace APFSib.ChainToBridge

open Matrix APFPaper6.TurnRule3 APFSib.Links APFSib.ChainJoined APFSib.NumberAsArms APFBridge

/-- 1. The bridge's reading of a number is the two arms, each read as one complex number. -/
theorem the_bridges_reading_of_a_number_is_the_two_arms_each_read_as_one_complex_number (q : Num4) :
    APFBridge.vec q 0 = ⟨armsPlain q 0, armsPlain q 1⟩ ∧
      APFBridge.vec q 1 = ⟨armsPlain q 2, armsPlain q 3⟩ := by
  constructor <;> simp [APFBridge.vec, cpart, armsPlain]

/-- 2. Multiplying by the complex unit in the bridge's reading is the turn in place by the grid's unit,
and that turn is the common knock of the two arms. -/
theorem multiplying_by_the_complex_unit_in_the_bridges_reading_is_the_turn_in_place_by_the_grids_unit_which_is_the_common_knock
    (q : Num4) :
    (∀ s : Bool, cpart s (iTurn q) = Complex.I * cpart s q) ∧
    armsPlain (iTurn q) = knockBoth *ᵥ armsPlain q :=
  ⟨fun s => cpart_iTurn s q,
    (read_part_for_part_the_common_quarter_turn_and_the_turn_in_place_by_the_grids_unit_are_the_common_knock
      q).2⟩

/-- 3. The complex unit the bridge reads with is the central square root of minus one of the algebra the
counts generate. -/
theorem the_complex_unit_the_bridge_reads_with_is_the_central_square_root_of_minus_one_of_what_the_counts_generate :
    (∀ (s : Bool) (q : Num4), cpart s (iTurn q) = Complex.I * cpart s q) ∧
    (∀ q : Num4, armsPlain (iTurn q) = knockBoth *ᵥ armsPlain q) ∧
    knockBoth ∈ StarAlgebra.adjoin ℝ (effects operationsOnAWay) ∧
    (∀ b ∈ StarAlgebra.adjoin ℝ (effects operationsOnAWay), knockBoth * b = b * knockBoth) ∧
    knockBoth * knockBoth = -1 := by
  obtain ⟨-, hk, hC, hsq⟩ :=
    the_librarys_number_at_a_place_is_an_instance_the_turn_in_place_by_the_grids_unit_is_a_central_square_root_of_minus_one_of_what_the_counts_generate
  exact ⟨fun s q => cpart_iTurn s q,
    fun q =>
      (read_part_for_part_the_common_quarter_turn_and_the_turn_in_place_by_the_grids_unit_are_the_common_knock
        q).2,
    hk, hC, hsq⟩

end APFSib.ChainToBridge
