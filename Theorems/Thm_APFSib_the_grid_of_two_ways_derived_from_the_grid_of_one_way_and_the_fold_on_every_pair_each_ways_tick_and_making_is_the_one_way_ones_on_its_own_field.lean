/-
APF Foundation Ledger — theorem node (Sib, 2026-12-16; research, record 196)
name: APFSib_the_grid_of_two_ways_derived_from_the_grid_of_one_way_and_the_fold_on_every_pair_each_ways_tick_and_making_is_the_one_way_ones_on_its_own_field
title: The grid of two ways, derived from the grid of one way and the fold: on every pair, each way's tick and
 making is the one-way one on its own field
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 16:08 Pacific: "I derive bothi" (read: derive both, the fold and the grid of two
 ways). Sib 535 listed the grid of two ways (APFPaper6.TwoWaysGrid: tickFirst, tickSecond, madeFirstF, madeSecondF,
 pairOf) as supplied. Used: the grid of one way (APFPaper6.MarkGrid.tickField, onlyAt; MarkWorld.relay, partOn) and
 the fold (the theorem file beside this one).
status: PROVED (standard axioms).
statement: in words. A pair is the joint of the first way's field and the second's: at each pair of places, the
 first way's number on each heading times the second way's number, in the one ring of Gaussian numbers (the fold).
 1. The world's pair, read on each pair of headings, is the Gaussian product of the two ways' numbers there: the
    product of the fold's theorem, with value one at one and one.
 2. So a quarter turn of either way's number turns the pair by the one quarter turn of the joint.
 3. The one-way rule (the relay) keeps a Gaussian multiple: it is a map of the one ring.
 4. So the one-way tick keeps a Gaussian multiple of a field.
 5. The first way's tick of the grid of two ways, on a pair, is the pair of the one-way tick of the first field and
    the second field as it was.
 6. The second way's tick, on a pair, is the pair of the first field as it was and the one-way tick of the second.
 7. The first way's making at a place on a side, on a pair, is the pair of the one-way making of the first field
    (its part on that side at that place alone) and the second field.
 8. The second way's making, on a pair, is the pair of the first field and the one-way making of the second.
note: What it shows. On pairs, the grid of two ways is the grid of one way acting on each way's own field, the pair
 taken in the one ring. Each fragment's field map adds (Sib 538), and a field that is a sum of pairs therefore moves
 as its pairs do. So the grid of two ways is no longer supplied beside the grid of one way: it is that grid, once for
 each way, on the fold. What stays supplied is the grid of one way itself (record 107 and the relay; Sib 519 to 521
 on the relay), and the reading of a joint at a pair of headings on two outputs (call 8, record 141). Not shown:
 that every joint field is a finite sum of pairs (a field with infinitely many places is not). Research row: not an
 installed count change (record 196). No lane. No claim that the transfer is forced, that the carrier gap is closed
 or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_fold_derived_a_pairing_of_two_gaussian_numbers_on_two_outputs_is_the_product_or_the_mirror_product_and_read_the_same_way_round_it_is_the_product
import Theorems.Thm_APFOne_the_grids_own_words_ending_in_their_context_generate_every_move_at_a_pair_of_places_a_round_of_six_hops_returns_a_way_and_four_rounds_give_its_turn_there

set_option autoImplicit false

namespace APFSib.TheTwoWayGridFromOne

open APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid APFOne.GridK4 APFOccupant.Crossings

/-- 1. The world's pair, read on each pair of headings, is the Gaussian product. -/
theorem the_worlds_pair_is_the_gaussian_product (a b : Num4) :
    ((⟨(TwoWays.pairOf a b).1.r, (TwoWays.pairOf a b).1.x⟩ : GaussianInt) = ⟨a.r, a.x⟩ * ⟨b.r, b.x⟩) ∧
    ((⟨(TwoWays.pairOf a b).1.y, (TwoWays.pairOf a b).1.z⟩ : GaussianInt) = ⟨a.r, a.x⟩ * ⟨b.y, b.z⟩) ∧
    ((⟨(TwoWays.pairOf a b).2.r, (TwoWays.pairOf a b).2.x⟩ : GaussianInt) = ⟨a.y, a.z⟩ * ⟨b.r, b.x⟩) ∧
    ((⟨(TwoWays.pairOf a b).2.y, (TwoWays.pairOf a b).2.z⟩ : GaussianInt) = ⟨a.y, a.z⟩ * ⟨b.y, b.z⟩) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp [TwoWays.pairOf, TwoWays.cmul] <;> ring

/-- 2. A quarter turn of either way's number turns the pair by the joint's one quarter turn. -/
theorem a_quarter_turn_of_either_way_is_the_joints_one_quarter_turn (a b : Num4) :
    TwoWays.pairOf (TwoWays.quarter a) b = TwoWays.jquarter (TwoWays.pairOf a b) ∧
    TwoWays.pairOf a (TwoWays.quarter b) = TwoWays.jquarter (TwoWays.pairOf a b) := by
  refine ⟨?_, ?_⟩ <;> refine Prod.ext ?_ ?_ <;> ext <;>
    simp [TwoWays.pairOf, TwoWays.cmul, TwoWays.quarter, TwoWays.jquarter] <;> ring

/-- 3. The one-way rule keeps a Gaussian multiple. -/
theorem the_relay_keeps_a_gaussian_multiple (c1 c2 : ℤ) (q : Num4) :
    MarkWorld.relay (TwoWays.cmul c1 c2 q) = TwoWays.cmul c1 c2 (MarkWorld.relay q) := by
  ext <;> simp [MarkWorld.relay, TwoWays.cmul] <;> ring

/-- 4. The one-way tick keeps a Gaussian multiple of a field. -/
theorem the_one_way_tick_keeps_a_gaussian_multiple (k : Fin 3) (c1 c2 : ℤ) (ψ : V3 → Num4) :
    MarkGrid.tickField k (fun p => TwoWays.cmul c1 c2 (ψ p)) =
      fun p => TwoWays.cmul c1 c2 (MarkGrid.tickField k ψ p) := by
  funext p
  ext <;> simp only [MarkGrid.tickField, the_relay_keeps_a_gaussian_multiple] <;> simp [TwoWays.cmul]

theorem the_pair_exchanged (a b : Num4) :
    swapJ (TwoWays.pairOf a b) = (TwoWays.cmul b.r b.x a, TwoWays.cmul b.y b.z a) := by
  refine Prod.ext ?_ ?_ <;> ext <;> simp [swapJ, TwoWays.pairOf, TwoWays.cmul] <;> ring

/-- 5. The first way's tick, on a pair, is the one-way tick of the first field. -/
theorem the_first_ways_tick_on_a_pair (k : Fin 3) (ψ φ : V3 → Num4) :
    tickFirst k (pairF ψ φ) = pairF (MarkGrid.tickField k ψ) φ := by
  funext p q
  simp only [tickFirst, pairF, the_pair_exchanged]
  rw [the_one_way_tick_keeps_a_gaussian_multiple, the_one_way_tick_keeps_a_gaussian_multiple,
    ← the_pair_exchanged, swap_swap]

/-- 6. The second way's tick, on a pair, is the one-way tick of the second field. -/
theorem the_second_ways_tick_on_a_pair (k : Fin 3) (ψ φ : V3 → Num4) :
    tickSecond k (pairF ψ φ) = pairF ψ (MarkGrid.tickField k φ) := by
  funext p q
  simp only [tickSecond, pairF, TwoWays.pairOf]
  rw [the_one_way_tick_keeps_a_gaussian_multiple, the_one_way_tick_keeps_a_gaussian_multiple]

/-- 7. The first way's making, on a pair, is the one-way making of the first field. -/
theorem the_first_ways_making_on_a_pair (p : V3) (s : Bool) (ψ φ : V3 → Num4) :
    madeFirstF p s (pairF ψ φ) = pairF (MarkGrid.onlyAt p (MarkWorld.partOn s (ψ p))) φ := by
  funext p' q
  simp only [madeFirstF, pairF, MarkGrid.onlyAt]
  split_ifs with h
  · cases s <;> refine Prod.ext ?_ ?_ <;> ext <;>
      simp [TwoWays.gainFirst, TwoWays.pairOf, TwoWays.cmul, MarkWorld.partOn]
  · refine Prod.ext ?_ ?_ <;> ext <;> simp [zeroJ, TwoWays.pairOf, TwoWays.cmul]

/-- 8. The second way's making, on a pair, is the one-way making of the second field. -/
theorem the_second_ways_making_on_a_pair (q : V3) (t : Bool) (ψ φ : V3 → Num4) :
    madeSecondF q t (pairF ψ φ) = pairF ψ (MarkGrid.onlyAt q (MarkWorld.partOn t (φ q))) := by
  funext p q'
  simp only [madeSecondF, pairF, MarkGrid.onlyAt]
  split_ifs with h
  · cases t <;> refine Prod.ext ?_ ?_ <;> ext <;>
      simp [TwoWays.gainSecond, TwoWays.pairOf, TwoWays.cmul, MarkWorld.partOn]
  · refine Prod.ext ?_ ?_ <;> ext <;> simp [zeroJ, TwoWays.pairOf, TwoWays.cmul]

end APFSib.TheTwoWayGridFromOne
