/-
APF Foundation Ledger — theorem node DRAFT (Sib, 2026-12-17; not gated, not reviewed)
name: APFSib_the_chains_own_ticks_through_links_are_two_source_ticks_of_its_arrays_one_shared_field_is_gauge_covariant_on_them_and_record_200s_other_order_reverses_the_knock
title: P10, the loose ends tightened. The chain's own ticks through links (APFSib.Links.tickFirstThrough and
 tickSecondThrough), laid into P10's sector, are two-source ticks of their arrays (the part, the link's power of the
 knock, the relay). With one link field read by both ways, the chain's own ticks are gauge covariant under one turn at
 each place shared by both ways. And reading a way in the other order of its outputs, the exchange of row 1520, is
 the conjugation followed by a quarter turn: it reverses the knock
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-17 18:17: "Tighten the loose stuff", of Closet dfeffcb (Sib 584), whose limits
 were: the chain's tickThrough read, not typed, as a two-source tick; the shared field's ticks this seat's own; the
 other order this seat's reading of record 200.
status: theorems on the chain's APFSib.Links (iTurn, iPow, trueFrom, tickFirstThrough, tickSecondThrough,
 turnFirstAtEach, turnSecondAtEach, turnLinks), APFPaper6.TwoWaysGrid.swapJ, APFPaper6.MarkWorld.relay and
 APFPaper6.MarkGrid (behind, ahead, the_place_ahead_of_the_place_behind), and on this seat's supplied definitions.
 Research under record 196; no count change.
statement: in words.
 1. The chain's turn in place by i is the common quarter turn of a number, and its turn by n is the knock n.val times.
 2. The knock taken a number of times depends only on that number modulo four; turns by two counts modulo four add.
 3. An array that respects the knock is opM of its first and third columns.
 4. A two-source map with arrays opM on each source, applied to the first way's number at each part of the second, is
    those arrays on the first way in P10's sector; applied to the second way's, they act on the second way. So for any
    arrays that respect the knock.
 5. What the chain's tick does at a place has the arrays tickA (from behind) and tickB (from ahead), and both respect
    the knock; a product of three arrays that respect the knock respects it.
 6. The chain's tickFirstThrough, laid into P10's sector, is the two-source tick of tickA and tickB from behind and
    ahead; tickSecondThrough is the same on the second way.
 7. The chain's turnFirstAtEach and turnSecondAtEach, laid in, are the knock to g p on the first way and to g q on the
    second; one shared turn at each place is sharedGauge with counts (g p).val.
 8. embedP10 is one to one.
 9. With one link field lnk read by both ways and one turn g at each place shared by both, the chain's own ticks of
    either way are gauge covariant: tick through turnLinks k g lnk of the turned field is the turned tick.
 10. Reading a number in the other order of its outputs (each ring's two outputs exchanged, the X of row 1520) is the
     conjugation followed by the quarter turn, and it reverses the knock.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheChainsTickThroughLinksOnTheArraysTwoSourceMapsTheirArraysAndOneSharedTurnAtEachPlace
import Theorems.Thm_APFSib_the_chains_joint_is_P10s_sector_with_its_turns_and_one_way_operations_an_operation_keeps_the_sector_iff_it_respects_the_knock_one_shared_field_ticks_covariantly
import Theorems.Thm_APFPaper6_marks_on_the_grid_a_way_between_places_meets_marks

set_option autoImplicit false

namespace APFSib.P10Tightened

open APFPaper6.TurnRule3 APFPaper6.TwoWays APFSib.TheSharedTurnAndTheTwoSectors APFSib.P10Formalized Matrix

/-- 1. The chain's turn in place by i is the common quarter turn of a number. -/
theorem the_chains_turn_by_i_is_the_quarter_turn (q : Num4) : APFSib.Links.iTurn q = quarter q := by
  apply Num4.ext <;> simp [APFSib.Links.iTurn, turnInPlace, qmul, quarter]

theorem the_chains_turn_by_i_iterated (m : ℕ) (q : Num4) :
    vec (APFSib.Links.iTurn^[m] q) = knockM ^ m *ᵥ vec q := by
  induction m generalizing q with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih, the_chains_turn_by_i_is_the_quarter_turn,
      (the_arrays_are_the_chains_maps q q q q q).1, Matrix.mulVec_mulVec, ← pow_succ]

/-- 1. The chain's turn by n is the knock n.val times. -/
theorem the_chains_turn_by_n_is_the_knock_n_times (n : ZMod 4) (q : Num4) :
    vec (APFSib.Links.iPow n q) = knockM ^ n.val *ᵥ vec q :=
  the_chains_turn_by_i_iterated n.val q

/-- 2. The knock taken a number of times depends only on that number modulo four. -/
theorem the_knock_depends_on_the_count_modulo_four (n : ℕ) : knockM ^ n = knockM ^ (n % 4) := by
  conv_lhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, the_knock_four_times_does_nothing, one_pow,
    Matrix.one_mul]

/-- 2. Turns by two counts modulo four add. -/
theorem turns_by_two_counts_add (a b : ZMod 4) : knockM ^ a.val * knockM ^ b.val = knockM ^ (a + b).val := by
  rw [← pow_add, ZMod.val_add, the_knock_depends_on_the_count_modulo_four (a.val + b.val)]

/-- 3. An array that respects the knock is opM of its first and third columns. -/
theorem an_array_that_respects_the_knock_is_an_opM (M : Matrix (Fin 4) (Fin 4) ℤ)
    (h : M * knockM = knockM * M) :
    M = opM ⟨M 0 0, M 1 0, M 2 0, M 3 0⟩ ⟨M 0 2, M 1 2, M 2 2, M 3 2⟩ := by
  have r := fun i j => congrFun (congrFun h i) j
  have r00 := r 0 0
  have r10 := r 1 0
  have r20 := r 2 0
  have r30 := r 3 0
  have r02 := r 0 2
  have r12 := r 1 2
  have r22 := r 2 2
  have r32 := r 3 2
  simp [knockM, Matrix.mul_apply, Fin.sum_univ_four] at r00 r10 r20 r30 r02 r12 r22 r32
  ext i j
  fin_cases i <;> fin_cases j <;> simp [opM] <;> linarith

/-- 4. A two-source map with arrays opM, on the first way's number at each part of the second. -/
theorem a_two_source_map_with_opM_arrays_on_the_first_way (h : Num4 → Num4 → Num4) (A1 B1 A2 B2 : Num4)
    (hh : ∀ u w, vec (h u w) = opM A1 B1 *ᵥ vec u + opM A2 B2 *ᵥ vec w) (J1 J2 : Joint2) :
    embedP10 (colTwo h J1 J2) = opM A1 B1 * embedP10 J1 + opM A2 B2 * embedP10 J2 := by
  have e1 := hh (APFPaper6.TwoWaysGrid.swapJ J1).1 (APFPaper6.TwoWaysGrid.swapJ J2).1
  have e2 := hh (APFPaper6.TwoWaysGrid.swapJ J1).2 (APFPaper6.TwoWaysGrid.swapJ J2).2
  have f10 := congrFun e1 0
  have f11 := congrFun e1 1
  have f12 := congrFun e1 2
  have f13 := congrFun e1 3
  have f20 := congrFun e2 0
  have f21 := congrFun e2 1
  have f22 := congrFun e2 2
  have f23 := congrFun e2 3
  simp [vec, opM, APFPaper6.TwoWaysGrid.swapJ]
    at f10 f11 f12 f13 f20 f21 f22 f23
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [embedP10, colTwo, APFPaper6.TwoWaysGrid.swapJ, opM] <;>
    linarith

/-- 4. A two-source map with arrays opM, on the second way's number at each part of the first. -/
theorem a_two_source_map_with_opM_arrays_on_the_second_way (h : Num4 → Num4 → Num4) (A1 B1 A2 B2 : Num4)
    (hh : ∀ u w, vec (h u w) = opM A1 B1 *ᵥ vec u + opM A2 B2 *ᵥ vec w) (J1 J2 : Joint2) :
    embedP10 (rowTwo h J1 J2) = embedP10 J1 * (opM A1 B1)ᵀ + embedP10 J2 * (opM A2 B2)ᵀ := by
  have e1 := hh J1.1 J2.1
  have e2 := hh J1.2 J2.2
  have f10 := congrFun e1 0
  have f11 := congrFun e1 1
  have f12 := congrFun e1 2
  have f13 := congrFun e1 3
  have f20 := congrFun e2 0
  have f21 := congrFun e2 1
  have f22 := congrFun e2 2
  have f23 := congrFun e2 3
  simp [vec, opM] at f10 f11 f12 f13 f20 f21 f22 f23
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [embedP10, rowTwo, opM, Matrix.vecMul, dotProduct, Fin.sum_univ_four] <;> linarith

/-- 4. So for any arrays that respect the knock, on the first way. -/
theorem a_two_source_map_on_the_first_way_is_its_arrays (h : Num4 → Num4 → Num4)
    (M1 M2 : Matrix (Fin 4) (Fin 4) ℤ) (hh : ∀ u w, vec (h u w) = M1 *ᵥ vec u + M2 *ᵥ vec w)
    (h1 : M1 * knockM = knockM * M1) (h2 : M2 * knockM = knockM * M2) (J1 J2 : Joint2) :
    embedP10 (colTwo h J1 J2) = M1 * embedP10 J1 + M2 * embedP10 J2 := by
  have hM1 := an_array_that_respects_the_knock_is_an_opM M1 h1
  have hM2 := an_array_that_respects_the_knock_is_an_opM M2 h2
  rw [hM1, hM2]
  exact a_two_source_map_with_opM_arrays_on_the_first_way h _ _ _ _
    (fun u w => by rw [← hM1, ← hM2]; exact hh u w) J1 J2

/-- 4. So for any arrays that respect the knock, on the second way. -/
theorem a_two_source_map_on_the_second_way_is_its_arrays (h : Num4 → Num4 → Num4)
    (M1 M2 : Matrix (Fin 4) (Fin 4) ℤ) (hh : ∀ u w, vec (h u w) = M1 *ᵥ vec u + M2 *ᵥ vec w)
    (h1 : M1 * knockM = knockM * M1) (h2 : M2 * knockM = knockM * M2) (J1 J2 : Joint2) :
    embedP10 (rowTwo h J1 J2) = embedP10 J1 * M1ᵀ + embedP10 J2 * M2ᵀ := by
  have hM1 := an_array_that_respects_the_knock_is_an_opM M1 h1
  have hM2 := an_array_that_respects_the_knock_is_an_opM M2 h2
  rw [hM1, hM2]
  exact a_two_source_map_with_opM_arrays_on_the_second_way h _ _ _ _
    (fun u w => by rw [← hM1, ← hM2]; exact hh u w) J1 J2

/-- 5. A product of three arrays that respect the knock respects it. -/
theorem a_product_of_three_arrays_that_respect_the_knock_respects_it (A B C : Matrix (Fin 4) (Fin 4) ℤ)
    (hA : A * knockM = knockM * A) (hB : B * knockM = knockM * B) (hC : C * knockM = knockM * C) :
    A * B * C * knockM = knockM * (A * B * C) := by
  rw [Matrix.mul_assoc A B C, Matrix.mul_assoc A (B * C) knockM, Matrix.mul_assoc B C knockM, hC,
    ← Matrix.mul_assoc B knockM C, hB, Matrix.mul_assoc knockM B C, ← Matrix.mul_assoc A knockM (B * C), hA,
    Matrix.mul_assoc]

/-- 5. What the chain's tick does at a place has the arrays tickA and tickB. -/
theorem what_the_chains_tick_does_at_a_place_has_the_arrays_tickA_and_tickB (k : Fin 3)
    (lnk : V3 → ZMod 4) (p : V3) (u w : Num4) :
    vec (tickSource k lnk p u w) = tickA k lnk p *ᵥ vec u + tickB k lnk p *ᵥ vec w := by
  have ht : ∀ a b : Num4, vec (APFSib.Links.trueFrom a b) = partOneM *ᵥ vec a + partTwoM *ᵥ vec b :=
    fun a b => (the_arrays_are_the_chains_maps a a b a a).2.2.2.2
  have hr : ∀ v : Num4, vec (APFPaper6.MarkWorld.relay v) = relayM *ᵥ vec v :=
    fun v => (the_arrays_are_the_chains_maps v v v v v).2.2.2.1
  unfold tickSource tickA tickB
  rw [ht, the_chains_turn_by_n_is_the_knock_n_times, the_chains_turn_by_n_is_the_knock_n_times, hr, hr,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- 5. Both respect the knock. -/
theorem tickA_and_tickB_respect_the_knock (k : Fin 3) (lnk : V3 → ZMod 4) (p : V3) :
    tickA k lnk p * knockM = knockM * tickA k lnk p ∧ tickB k lnk p * knockM = knockM * tickB k lnk p := by
  obtain ⟨hR, h1, h2, -, -, -⟩ := which_arrays_respect_the_knock ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ 0
  exact ⟨a_product_of_three_arrays_that_respect_the_knock_respects_it _ _ _ h1
      (pow_mul_comm' knockM _) hR,
    a_product_of_three_arrays_that_respect_the_knock_respects_it _ _ _ h2 (pow_mul_comm' knockM _) hR⟩

/-- 6. The chain's tickFirstThrough, laid into P10's sector, is the two-source tick of tickA and tickB. -/
theorem the_chains_first_tick_through_links_is_the_two_source_tick_of_its_arrays (k : Fin 3)
    (lnk : V3 → ZMod 4) (Ψ : APFPaper6.TwoWaysGrid.JField) (p q : V3) :
    embedP10 (APFSib.Links.tickFirstThrough k lnk Ψ p q) =
      twoSourceTick (tickA k lnk) (tickB k lnk) (APFPaper6.MarkGrid.behind k) (APFPaper6.MarkGrid.ahead k)
        (fun p' q' => embedP10 (Ψ p' q')) p q := by
  have e : APFSib.Links.tickFirstThrough k lnk Ψ p q =
      colTwo (tickSource k lnk p) (Ψ (APFPaper6.MarkGrid.behind k p) q) (Ψ (APFPaper6.MarkGrid.ahead k p) q) := rfl
  rw [e, a_two_source_map_on_the_first_way_is_its_arrays (tickSource k lnk p) (tickA k lnk p) (tickB k lnk p)
    (what_the_chains_tick_does_at_a_place_has_the_arrays_tickA_and_tickB k lnk p)
    (tickA_and_tickB_respect_the_knock k lnk p).1 (tickA_and_tickB_respect_the_knock k lnk p).2]
  rfl

/-- 6. The chain's tickSecondThrough, laid in, is the same on the second way. -/
theorem the_chains_second_tick_through_links_is_the_two_source_tick_of_its_arrays (k : Fin 3)
    (lnk : V3 → ZMod 4) (Ψ : APFPaper6.TwoWaysGrid.JField) (p q : V3) :
    embedP10 (APFSib.Links.tickSecondThrough k lnk Ψ p q) =
      embedP10 (Ψ p (APFPaper6.MarkGrid.behind k q)) * (tickA k lnk q)ᵀ +
        embedP10 (Ψ p (APFPaper6.MarkGrid.ahead k q)) * (tickB k lnk q)ᵀ := by
  have e : APFSib.Links.tickSecondThrough k lnk Ψ p q =
      rowTwo (tickSource k lnk q) (Ψ p (APFPaper6.MarkGrid.behind k q)) (Ψ p (APFPaper6.MarkGrid.ahead k q)) := rfl
  rw [e]
  exact a_two_source_map_on_the_second_way_is_its_arrays (tickSource k lnk q) (tickA k lnk q) (tickB k lnk q)
    (what_the_chains_tick_does_at_a_place_has_the_arrays_tickA_and_tickB k lnk q)
    (tickA_and_tickB_respect_the_knock k lnk q).1 (tickA_and_tickB_respect_the_knock k lnk q).2 _ _

/-- 7. One turn at each place shared by both ways, laid in, is sharedGauge with counts (g p).val. -/
theorem one_shared_turn_at_each_place_is_the_shared_gauge (g : V3 → ZMod 4)
    (Ψ : APFPaper6.TwoWaysGrid.JField) (p q : V3) :
    embedP10 (sharedTurnAtEach g Ψ p q) = knockM ^ (g p).val * embedP10 (Ψ p q) * (knockM ^ (g q).val)ᵀ := by
  have hz : (0 : Matrix (Fin 4) (Fin 4) ℤ) * knockM = knockM * 0 := by simp
  have hk : ∀ n : ℕ, knockM ^ n * knockM = knockM * knockM ^ n := fun n => pow_mul_comm' knockM n
  have hv : ∀ (n : ZMod 4) (u w : Num4),
      vec (APFSib.Links.iPow n u) = knockM ^ n.val *ᵥ vec u + (0 : Matrix (Fin 4) (Fin 4) ℤ) *ᵥ vec w := by
    intro n u w
    rw [the_chains_turn_by_n_is_the_knock_n_times]
    simp
  have e1 : sharedTurnAtEach g Ψ p q =
      colTwo (fun u _ => APFSib.Links.iPow (g p) u) (APFSib.Links.turnSecondAtEach g Ψ p q)
        (APFSib.Links.turnSecondAtEach g Ψ p q) := rfl
  have e2 : APFSib.Links.turnSecondAtEach g Ψ p q =
      rowTwo (fun u _ => APFSib.Links.iPow (g q) u) (Ψ p q) (Ψ p q) := rfl
  rw [e1, a_two_source_map_on_the_first_way_is_its_arrays _ (knockM ^ (g p).val) 0 (hv (g p)) (hk _) hz, e2,
    a_two_source_map_on_the_second_way_is_its_arrays _ (knockM ^ (g q).val) 0 (hv (g q)) (hk _) hz]
  simp [Matrix.mul_assoc]

/-- 8. embedP10 is one to one. -/
theorem embedP10_is_one_to_one (J1 J2 : Joint2) (h : embedP10 J1 = embedP10 J2) : J1 = J2 := by
  rw [← readP10_undoes_embedP10 J1, h, readP10_undoes_embedP10]

theorem the_shared_turn_carries_tickA (k : Fin 3) (g lnk : V3 → ZMod 4) (p : V3) (X : Matrix (Fin 4) (Fin 4) ℤ) :
    tickA k (APFSib.Links.turnLinks k g lnk) p * (knockM ^ (g (APFPaper6.MarkGrid.behind k p)).val * X) =
      knockM ^ (g p).val * (tickA k lnk p * X) := by
  obtain ⟨hR, h1, -, -, -, -⟩ := which_arrays_respect_the_knock ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ 0
  have hRn : ∀ n : ℕ, relayM * knockM ^ n = knockM ^ n * relayM := fun n => (Commute.pow_right hR n).eq
  have h1n : ∀ n : ℕ, partOneM * knockM ^ n = knockM ^ n * partOneM := fun n => (Commute.pow_right h1 n).eq
  have hL : APFSib.Links.turnLinks k g lnk (APFPaper6.MarkGrid.behind k p) + g (APFPaper6.MarkGrid.behind k p) =
      g p + lnk (APFPaper6.MarkGrid.behind k p) := by
    unfold APFSib.Links.turnLinks
    rw [APFPaper6.MarkGrid.the_place_ahead_of_the_place_behind]
    ring
  unfold tickA
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc relayM, hRn, Matrix.mul_assoc, ← Matrix.mul_assoc (knockM ^ _ ) (knockM ^ _),
    turns_by_two_counts_add, hL, ← turns_by_two_counts_add]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc partOneM (knockM ^ (g p).val), h1n]
  simp only [Matrix.mul_assoc]

theorem the_shared_turn_carries_tickB (k : Fin 3) (g lnk : V3 → ZMod 4) (p : V3) (X : Matrix (Fin 4) (Fin 4) ℤ) :
    tickB k (APFSib.Links.turnLinks k g lnk) p * (knockM ^ (g (APFPaper6.MarkGrid.ahead k p)).val * X) =
      knockM ^ (g p).val * (tickB k lnk p * X) := by
  obtain ⟨hR, -, h2, -, -, -⟩ := which_arrays_respect_the_knock ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ 0
  have hRn : ∀ n : ℕ, relayM * knockM ^ n = knockM ^ n * relayM := fun n => (Commute.pow_right hR n).eq
  have h2n : ∀ n : ℕ, partTwoM * knockM ^ n = knockM ^ n * partTwoM := fun n => (Commute.pow_right h2 n).eq
  have hL : -(APFSib.Links.turnLinks k g lnk p) + g (APFPaper6.MarkGrid.ahead k p) = g p + -(lnk p) := by
    unfold APFSib.Links.turnLinks
    ring
  unfold tickB
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc relayM, hRn, Matrix.mul_assoc, ← Matrix.mul_assoc (knockM ^ _ ) (knockM ^ _),
    turns_by_two_counts_add, hL, ← turns_by_two_counts_add]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc partTwoM (knockM ^ (g p).val), h2n]
  simp only [Matrix.mul_assoc]

theorem the_shared_turn_carries_tickA_on_the_second_way (k : Fin 3) (g lnk : V3 → ZMod 4) (q : V3) :
    (knockM ^ (g (APFPaper6.MarkGrid.behind k q)).val)ᵀ * (tickA k (APFSib.Links.turnLinks k g lnk) q)ᵀ =
      (tickA k lnk q)ᵀ * (knockM ^ (g q).val)ᵀ := by
  rw [← Matrix.transpose_mul, ← Matrix.transpose_mul]
  congr 1
  have := the_shared_turn_carries_tickA k g lnk q 1
  simpa using this

theorem the_shared_turn_carries_tickB_on_the_second_way (k : Fin 3) (g lnk : V3 → ZMod 4) (q : V3) :
    (knockM ^ (g (APFPaper6.MarkGrid.ahead k q)).val)ᵀ * (tickB k (APFSib.Links.turnLinks k g lnk) q)ᵀ =
      (tickB k lnk q)ᵀ * (knockM ^ (g q).val)ᵀ := by
  rw [← Matrix.transpose_mul, ← Matrix.transpose_mul]
  congr 1
  have := the_shared_turn_carries_tickB k g lnk q 1
  simpa using this

/-- 9. With one link field read by both ways and one turn at each place shared by both, the chain's own ticks of
either way are gauge covariant. -/
theorem the_chains_ticks_through_one_shared_link_field_are_gauge_covariant (k : Fin 3) (g lnk : V3 → ZMod 4)
    (Ψ : APFPaper6.TwoWaysGrid.JField) :
    APFSib.Links.tickFirstThrough k (APFSib.Links.turnLinks k g lnk) (sharedTurnAtEach g Ψ) =
        sharedTurnAtEach g (APFSib.Links.tickFirstThrough k lnk Ψ) ∧
      APFSib.Links.tickSecondThrough k (APFSib.Links.turnLinks k g lnk) (sharedTurnAtEach g Ψ) =
        sharedTurnAtEach g (APFSib.Links.tickSecondThrough k lnk Ψ) := by
  constructor
  · funext p q
    apply embedP10_is_one_to_one
    rw [the_chains_first_tick_through_links_is_the_two_source_tick_of_its_arrays,
      one_shared_turn_at_each_place_is_the_shared_gauge, the_chains_first_tick_through_links_is_the_two_source_tick_of_its_arrays]
    unfold twoSourceTick
    simp only [one_shared_turn_at_each_place_is_the_shared_gauge, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul,
      the_shared_turn_carries_tickA, the_shared_turn_carries_tickB]
  · funext p q
    apply embedP10_is_one_to_one
    rw [the_chains_second_tick_through_links_is_the_two_source_tick_of_its_arrays]
    conv_rhs => rw [one_shared_turn_at_each_place_is_the_shared_gauge,
      the_chains_second_tick_through_links_is_the_two_source_tick_of_its_arrays]
    simp only [one_shared_turn_at_each_place_is_the_shared_gauge, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul,
      the_shared_turn_carries_tickA_on_the_second_way, the_shared_turn_carries_tickB_on_the_second_way]

/-- 10. Reading a number in the other order of its outputs is the conjugation followed by the quarter turn, and it
reverses the knock. -/
theorem the_other_order_of_outputs_is_the_conjugation_then_the_quarter_turn_and_reverses_the_knock (v : Num4) :
    swapOrder *ᵥ vec v = vec ⟨v.x, v.r, v.z, v.y⟩ ∧ swapOrder = knockM * barM ∧
      swapOrder * knockM = -(knockM * swapOrder) := by
  refine ⟨?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> simp [swapOrder, vec, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [swapOrder, knockM, barM, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [swapOrder, knockM, Matrix.mul_apply, Fin.sum_univ_four]

end APFSib.P10Tightened
