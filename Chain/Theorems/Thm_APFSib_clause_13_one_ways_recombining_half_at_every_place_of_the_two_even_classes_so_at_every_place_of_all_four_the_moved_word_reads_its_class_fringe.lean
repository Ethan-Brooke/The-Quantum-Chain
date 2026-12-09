/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-28; not gated, not reviewed)
name: APFSib_clause_13_one_ways_recombining_half_at_every_place_of_the_two_even_classes_so_at_every_place_of_all_four_the_moved_word_reads_its_class_fringe
title: K3 clause 13, one way's recombining half under the tube form, at every place of the classes (0, 0) and (0, 1); with the classes (1, 0) and (1, 1) on file, at every place of all four classes the class's word moved there reads its class's fringe
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Amendment E, item E-S3, first small item (taken by the author 2026-11-27 22:05 Pacific: "I
 take E"), and the author's "Proceed" of 2026-11-28 06:26. This seat's S5 against row 85, point 1: parts 18 and 19
 give the classes (0, 0) and (0, 1) at their class places only. This seat's file of 2026-11-27 on the recombining
 half at every class (its fringes at the four class places and its two odd classes at every place), and the
 builder's tube-form theorem that every place reads as its class, used as they stand.
status: Theorems about the SUPPLIED world of record under the tube form, one way. Nothing is derived from the inputs.
statement: in words.
 1. At every place of the class (0, 0), the class's word moved there reads the class's fringe,
    5 w - 10 (x y - r z).
 2. At every place of the class (0, 1), likewise, 5 w + 10 (x y - r z).
 3. At every place, of whichever of the four classes, the class's word moved there reads its class's fringe.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K3, or clause 13, is discharged.
-/
import Theorems.Thm_APFSib_clause_13_the_recombining_half_under_the_tube_form_at_every_class_a_word_brings_a_places_two_parts_together_through_arms_of_equal_size_so_their_relative_turn_shows_as_a_full_fringe

set_option autoImplicit false

namespace APFSib.TubeLoops

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.Mirror APFOne.TubeForm

/-- 1. At every place with both first coordinates even, the class (0, 0) word moved there reads the same fringe. -/
theorem at_every_place_of_the_class_nought_nought_the_moved_word_reads_the_fringe (p : V3) (hx : p.x % 2 = 0)
    (hy : p.y % 2 = 0) (v : Num4) :
    recordWeightAt tubeFormLinks (moveWord (vsub p (classOf p)) (APFSib.Holonomy.threeTicks ++ [.make ⟨1, -1, 1⟩ true] ++
        APFSib.Holonomy.nineTicks ++ [.make ⟨0, 0, 0⟩ true])) true p v =
      5 * weight v - 10 * (v.x * v.y - v.r * v.z) := by
  rw [every_place_reads_as_its_class_under_the_tube_form, show classOf p = ⟨0, 0, 0⟩ by simp [classOf, hx, hy],
    the_class_nought_nought_record_weight_is_a_fringe]

/-- 2. At every place with even first coordinate and odd second, the class (0, 1) word moved there reads the same
fringe. -/
theorem at_every_place_of_the_class_nought_one_the_moved_word_reads_the_fringe (p : V3) (hx : p.x % 2 = 0)
    (hy : p.y % 2 = 1) (v : Num4) :
    recordWeightAt tubeFormLinks (moveWord (vsub p (classOf p)) (APFSib.Holonomy.threeTicks ++ [.make ⟨1, 2, 1⟩ true] ++
        APFSib.Holonomy.nineTicks ++ [.make ⟨0, 1, 0⟩ true])) true p v =
      5 * weight v + 10 * (v.x * v.y - v.r * v.z) := by
  rw [every_place_reads_as_its_class_under_the_tube_form, show classOf p = ⟨0, 1, 0⟩ by simp [classOf, hx, hy],
    the_class_nought_one_record_weight_is_a_fringe]

/-- 3. At every place, of whichever class, the class's word moved there reads its class's fringe. -/
theorem at_every_place_the_classs_recombining_word_moved_there_reads_its_classs_fringe (p : V3) (v : Num4) :
    (p.x % 2 = 0 → p.y % 2 = 0 →
      recordWeightAt tubeFormLinks (moveWord (vsub p (classOf p)) (APFSib.Holonomy.threeTicks ++
        [.make ⟨1, -1, 1⟩ true] ++ APFSib.Holonomy.nineTicks ++ [.make ⟨0, 0, 0⟩ true])) true p v =
        5 * weight v - 10 * (v.x * v.y - v.r * v.z)) ∧
    (p.x % 2 = 0 → p.y % 2 = 1 →
      recordWeightAt tubeFormLinks (moveWord (vsub p (classOf p)) (APFSib.Holonomy.threeTicks ++
        [.make ⟨1, 2, 1⟩ true] ++ APFSib.Holonomy.nineTicks ++ [.make ⟨0, 1, 0⟩ true])) true p v =
        5 * weight v + 10 * (v.x * v.y - v.r * v.z)) ∧
    (p.x % 2 = 1 → p.y % 2 = 0 →
      recordWeightAt tubeFormLinks (moveWord (vsub p (classOf p)) (APFSib.Holonomy.nineTicks ++
        [.make ⟨0, -1, -1⟩ true] ++ APFSib.Holonomy.threeTicks ++ [.make ⟨1, 0, 0⟩ true])) true p v =
        5 * weight v - 8 * (v.r * v.y + v.x * v.z) - 6 * (v.x * v.y - v.r * v.z)) ∧
    (p.x % 2 = 1 → p.y % 2 = 1 →
      recordWeightAt tubeFormLinks (moveWord (vsub p (classOf p)) (APFSib.Holonomy.nineTicks ++
        [.make ⟨0, 2, 1⟩ true] ++ APFSib.Holonomy.threeTicks ++ [.make ⟨1, 1, 0⟩ true])) true p v =
        5 * weight v - 8 * (v.r * v.y + v.x * v.z) + 6 * (v.x * v.y - v.r * v.z)) :=
  ⟨fun hx hy => at_every_place_of_the_class_nought_nought_the_moved_word_reads_the_fringe p hx hy v,
    fun hx hy => at_every_place_of_the_class_nought_one_the_moved_word_reads_the_fringe p hx hy v,
    fun hx hy => at_every_place_of_the_class_one_nought_the_moved_word_reads_the_fringe p hx hy v,
    fun hx hy => at_every_place_of_the_class_one_one_the_moved_word_reads_the_fringe p hx hy v⟩

end APFSib.TubeLoops
