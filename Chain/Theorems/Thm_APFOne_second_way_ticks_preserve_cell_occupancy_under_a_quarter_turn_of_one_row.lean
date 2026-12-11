/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-08; not gated, not reviewed)
name: APFOne_second_way_ticks_preserve_cell_occupancy_under_a_quarter_turn_of_one_row
title: Second-way ticks preserve cell occupancy under a quarter turn of one row
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The Seeker's native tree port, carried whole: MSG_seeker_076 (2026-12-08 18:37 Pacific),
 package seeker_076_fifth_tick_and_row_phase.zip (sha256
 43b3962bdfc5f77eb1def327a37b0ea62366aa5bcb145fd65be79c549c36bbaf), this file's code sha256
 a4c5e3ec948ced83e8800213c898b9f1647f4f08d1a4fc771028361e734c2720; matched at Sib's seat (Sib 273, section 1). The
 Seeker asks this seat to take the clean candidates into the assembly with row numbers. The author to this seat,
 2026-12-08 19:16 Pacific: "proceed". Row 513.
status: CARRIED. Every declaration and proof below this header is the Seeker's own, byte for byte; only this header
 is added. Proved as stated, about the supplied one world. Nothing is derived from the inputs.
statement: in words. (oneTick, allTicks) Ticks on the second way go with a quarter turn of the first row.
 (cellZero) So which cells hold something is the same with or without the turn. (relativeQuarter,
 differentRelative, sameSupportDifferentRelative) The turn changes the relative product by a quarter turn, so two
 fields with the same cells held can have different relative products.
note: Beside the chain: no end imports it. No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_AQuarterTurnOfOneRowOfTheJointField
import Definitions.Def_APFOne_TheRelativeProductOfTwoOpposedSlotsAndTheNextSixCyclicTicks
import Theorems.Thm_APFSib_the_grids_tick_read_through_quarter_turn_links_carries_a_quarter_turn_made_place_by_place_and_no_tick_through_links_carries_a_side_exchange

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.TwoWays APFPaper6.TwoWaysGrid
open APFSib.Links APFOne.OpposedHome APFOne.SixTicksHome APFOne.TheHandOfAPlace

namespace APFOne.SecondWayRowTurn

theorem oneTick (k : Fin 3) (links g : V3 → ZMod 4) (F : JField) :
    tickSecondThrough k links (rowTurn g F) = rowTurn g (tickSecondThrough k links F) := by
  funext p q
  exact Prod.ext (congrFun (the_common_quarter_turn_needs_no_change_of_links k (g p) links
    (fun q' => (F p q').1)) q) rfl

theorem allTicks (g : V3 → ZMod 4) (axes : List (Fin 3)) (F : JField) :
    along false axes (rowTurn g F) = rowTurn g (along false axes F) := by
  induction axes generalizing F with
  | nil => rfl
  | cons k ks ih =>
    change APFOne.OpposedHome.along false ks (tickSecondThrough k (tubeLinks k) (rowTurn g F)) = _
    rw [oneTick, ih]
    rfl

theorem cellZero (g : V3 → ZMod 4) (axes : List (Fin 3)) (F : JField) (p q : V3) :
    along false axes (rowTurn g F) p q = zeroJ ↔ along false axes F p q = zeroJ := by
  rw [allTicks]
  simp only [rowTurn, zeroJ, iPow_eq_zero_iff, Prod.ext_iff]
  
/-- One quarter turn really changes the relative product of a live opposed pair. -/
theorem relativeQuarter (j : Joint2) :
    relative (iPow 1 j.1, j.2) = (-(relative j).2, (relative j).1) := by
  have e : iPow 1 j.1 = iTurn j.1 := rfl
  rw [e, iTurn_apply]
  apply Prod.ext <;> simp [relative]
  ring

theorem differentRelative (j : Joint2) (h : relative j ≠ (0,0)) :
    relative (iPow 1 j.1, j.2) ≠ relative j := by
  rw [relativeQuarter]
  rcases hh : relative j with ⟨a,b⟩
  rw [hh] at h
  intro eq
  apply h
  simp only [Prod.mk.injEq] at eq ⊢
  omega

theorem sameSupportDifferentRelative (F : JField) (p q : V3) (live : relative (F p q) ≠ (0,0)) :
    relative (rowTurn (fun _ => 1) F p q) ≠ relative (F p q) ∧
    ∀ (word : List (Fin 3)) (a b : V3),
      (along false word (rowTurn (fun _ => 1) F) a b = zeroJ ↔ along false word F a b = zeroJ) :=
  ⟨differentRelative (F p q) live, fun word a b => cellZero _ word F a b⟩
end APFOne.SecondWayRowTurn
