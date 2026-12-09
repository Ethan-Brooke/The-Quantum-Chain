/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-27; not gated, not reviewed)
name: APFSib_K2_at_a_place_two_ways_turns_and_makings_generate_every_complex_map_of_the_joint_with_adjoints_among_words_self_adjoint_makings_and_a_positive_unital_state_from_each_held_joint
title: K2's clauses 4, 6, 10 and 12 at one place. In the world of two ways at a place, the matrices of the fragments (each way's two makings and each way's turn onto its next axis) generate, over the reals, every complex map of the joint; what commutes with them all is a complex multiple of the identity, the common quarter turn being i; the adjoint for the weight form is the conjugate transpose, and each fragment's adjoint is a real combination of words; the makings are self-adjoint idempotents; and each held joint gives a positive unital state, whose value on a making is the share of the weight that making leaves. At a place of the one world, by contrast, every action commutes with every other. With K1's ruled score read on pairs, all of this is said of the forced score
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 09:08 Pacific: "yes, proeed as advised" (call 34, whose advice took
 this seat's next steps: the match of passes 235 to 239, then K2's clauses 4, 6, 10 and 12 at one place). The note
 from Sib of 08:20, what remains for K2, sections 4 and 6. Paper 5 Supplement v7.33, lines 2742 to 2794 (S2, S3
 and S6). The world of two ways at a place, Def_APFPaper6_TwoWaysWorld, and Thm_APFPaper6_fully_round_forces_the_eighth_turn.
 Sib's files of the hinge and of the pair read together, and the builder's pass 239, all used as they stand.
status: Every statement is about SUPPLIED data: the world of two ways at a place, the one world's actions at a
 place, and a score meeting Sib's named conditions. Nothing is derived from the inputs. Nothing here says the
 weight, the state or any score is a probability, and nothing identifies the matrices with physical readouts.
statement: in words.
 A. A joint read as four complex numbers: its weight form is the sum of the products of its eight whole-number
    parts, and its weight is its weight form with itself. Each way's makings, each way's turn onto its next
    axis, the tie's makings and the common quarter turn act on the four numbers by their matrices.
 B. One way's matrices on the joint multiply, add, scale and take adjoints as that way's two-by-two matrices.
 C. Three turns of a way onto its next axis are two plus two i times the identity; in the world's own whole
    numbers, three turns of the first way multiply the joint by 2 + 2i. Six turns are eight times the common
    quarter turn.
 D. A word that runs acts on the joint by its matrix, the first fragment acting first.
 E. Clause 4 at a place: over the reals the fragments' matrices generate every complex four-by-four matrix.
 F. What commutes with every fragment's matrix is a real number plus a real multiple of the common quarter
    turn, whose square is minus the identity. At a place of the one world every action is diagonal in the
    corners, so any two real combinations of them commute; in the world of two ways at a place, a way's turn
    and its making do not commute.
 G. Clause 6 at a place: the adjoint for the weight form is the conjugate transpose. A making is its own
    adjoint; the common quarter turn's adjoint is three of it; sixteen times a turn's adjoint is eight times two
    turns less eight turns. So every real combination of words has its adjoint among them.
 H. Clause 10 at a place: each making is a self-adjoint idempotent, and a way's two makings add to the
    identity; the tie's two makings likewise. Every self-adjoint map of the joint is a real combination of words.
 I. Clause 12 at a place: the weight form of a thing with itself is never below nought; a self-adjoint
    idempotent is an effect, so each making is one; and each held joint of weight other than nought gives a real
    linear functional on all complex maps of the joint, one at the identity, never below nought on M* M, between
    nought and one on every effect, and on a making the share of the weight that making leaves.
 J. With a score that meets K1's ruled score read on pairs (call 34), the score is twice epsilon times the weight
    form; a making is its own adjoint for it; the state's value on a making is the score's share; and the
    builder's pass 239 holds of it with nothing supplied beyond K1 on pairs: turns keep it, ticks double it, a
    way's two makings share it out.
 K. The four clauses together.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K2, or any of its clauses, is discharged: these are typed at one place of a
 supplied world, a finite fragment, and the physical identification of the Supplement is not touched.
-/
import Definitions.Def_APFSib_TheJointAtAPlaceAsFourComplexNumbersAndTheMatricesOfWhatActsOnIt
import Theorems.Thm_APFSib_read_together_a_joints_record_is_the_pair_so_K1s_ruled_score_holds_the_corners_apart_forces_the_weight_makes_every_making_an_effect_and_is_faithful
import Theorems.Thm_APFOne_in_the_quarter_turn_one_world_every_turn_keeps_the_weight_each_tick_doubles_it_and_each_test_shares_it_out_so_the_forced_score_does_the_same

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.TwoWays Matrix Complex

namespace APFSib.Place

theorem wform_toC (J J' : Joint2) :
    wform (toC J) (toC J') = ∑ i, APFSib.Score.coords8 J i * APFSib.Score.coords8 J' i := by
  obtain ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩ := J
  obtain ⟨⟨a', b', c', d'⟩, ⟨e', f', g', h'⟩⟩ := J'
  simp [wform, toC, cpart, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, APFSib.Score.coords8,
    Fin.sum_univ_eight]
  ring

theorem jweight_eq_wform (J : Joint2) : (jweight J : ℝ) = wform (toC J) (toC J) := by
  rw [wform_toC]
  obtain ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩ := J
  simp [jweight, weight, APFSib.Score.coords8, Fin.sum_univ_eight]
  ring

theorem toC_gainFirst (s : Bool) (J : Joint2) : toC (gainFirst s J) = makingM true s *ᵥ toC J := by
  obtain ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩ := J
  funext ij
  obtain ⟨i, j⟩ := ij
  cases s <;> fin_cases i <;> fin_cases j <;>
    simp [toC, cpart, gainFirst, makingM, firstM, sideM, ix, mulVec, dotProduct, Fintype.sum_prod_type,
      Matrix.one_apply, single, Complex.ext_iff]

theorem toC_gainSecond (s : Bool) (J : Joint2) : toC (gainSecond s J) = makingM false s *ᵥ toC J := by
  obtain ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩ := J
  funext ij
  obtain ⟨i, j⟩ := ij
  cases s <;> fin_cases i <;> fin_cases j <;>
    simp [toC, cpart, gainSecond, APFPaper6.MarkWorld.partOn, makingM, secondM, sideM, ix, mulVec, dotProduct,
      Fintype.sum_prod_type, Matrix.one_apply, single, Complex.ext_iff]

theorem toC_gained (w s : Bool) (J : Joint2) : toC (gained w s J) = makingM w s *ᵥ toC J := by
  cases w
  · exact toC_gainSecond s J
  · exact toC_gainFirst s J

theorem toC_turnFirst (J : Joint2) : toC (turnFirst J) = firstM relayM *ᵥ toC J := by
  obtain ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩ := J
  funext ij
  obtain ⟨i, j⟩ := ij
  fin_cases i <;> fin_cases j <;>
    simp [toC, cpart, turnFirst, actFirst, cmul, nadd, firstM, relayM,
      mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply, Complex.ext_iff]

theorem toC_turnSecond (J : Joint2) : toC (turnSecond J) = secondM relayM *ᵥ toC J := by
  obtain ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩ := J
  funext ij
  obtain ⟨i, j⟩ := ij
  fin_cases i <;> fin_cases j <;>
    simp [toC, cpart, turnSecond, APFPaper6.MarkWorld.relay, secondM, relayM,
      mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply, Complex.ext_iff] <;> ring

theorem toC_gainPair (u : Bool) (J : Joint2) :
    toC (APFPaper6.TwoWaysGrid.gainPair u J) = pairM u *ᵥ toC J := by
  obtain ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩ := J
  funext ij
  obtain ⟨i, j⟩ := ij
  cases u <;> fin_cases i <;> fin_cases j <;>
    simp [toC, cpart, APFPaper6.TwoWaysGrid.gainPair, pairM, makingM, firstM, secondM, sideM, ix, mulVec,
      dotProduct, Fintype.sum_prod_type, Matrix.mul_apply, Matrix.one_apply, single, Complex.ext_iff]

theorem toC_jquarter (J : Joint2) : toC (jquarter J) = quarterM *ᵥ toC J := by
  obtain ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩ := J
  funext ij
  obtain ⟨i, j⟩ := ij
  fin_cases i <;> fin_cases j <;>
    simp [toC, cpart, jquarter, quarter, quarterM, mulVec, dotProduct, Matrix.one_apply, Complex.ext_iff]


/-! B. One way's matrices on the joint. -/

theorem firstM_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) : firstM (A * B) = firstM A * firstM B := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [firstM, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  rw [Finset.sum_comm]
  simp [mul_ite, ite_mul]

theorem secondM_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) : secondM (A * B) = secondM A * secondM B := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [secondM, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

theorem firstM_one : firstM 1 = 1 := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases h1 : i = j <;> by_cases h2 : k = l <;> simp [firstM, Matrix.one_apply, h1, h2]

theorem secondM_one : secondM 1 = 1 := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases h1 : i = j <;> by_cases h2 : k = l <;> simp [secondM, Matrix.one_apply, h1, h2]

theorem firstM_pow (A : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) : firstM (A ^ n) = firstM A ^ n := by
  induction n with
  | zero => simp [firstM_one]
  | succ n ih => rw [pow_succ, firstM_mul, ih, pow_succ]

theorem secondM_pow (A : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) : secondM (A ^ n) = secondM A ^ n := by
  induction n with
  | zero => simp [secondM_one]
  | succ n ih => rw [pow_succ, secondM_mul, ih, pow_succ]

theorem firstM_smul (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) : firstM (c • A) = c • firstM A := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [firstM, mul_assoc]

theorem secondM_smul (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) : secondM (c • A) = c • secondM A := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [secondM, mul_left_comm]

theorem firstM_sub (A B : Matrix (Fin 2) (Fin 2) ℂ) : firstM (A - B) = firstM A - firstM B := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [firstM, sub_mul]

theorem secondM_sub (A B : Matrix (Fin 2) (Fin 2) ℂ) : secondM (A - B) = secondM A - secondM B := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [secondM, mul_sub]

theorem firstM_conjTranspose (A : Matrix (Fin 2) (Fin 2) ℂ) : (firstM A)ᴴ = firstM Aᴴ := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [firstM, conjTranspose_apply, Matrix.one_apply, eq_comm]
  split_ifs <;> simp

theorem secondM_conjTranspose (A : Matrix (Fin 2) (Fin 2) ℂ) : (secondM A)ᴴ = secondM Aᴴ := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [secondM, conjTranspose_apply, Matrix.one_apply, eq_comm]
  split_ifs <;> simp

/-! C. Three turns of a way onto its next axis multiply by two plus two i. -/

theorem relay_cube : relayM ^ 3 = (2 + 2 * I) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [relayM, pow_succ, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num

theorem three_turns_of_the_first_way_onto_its_next_axis_multiply_by_two_plus_two_i :
    firstM relayM ^ 3 = (2 + 2 * I) • (1 : Matrix Ix Ix ℂ) := by
  rw [← firstM_pow, relay_cube, firstM_smul, firstM_one]

theorem three_turns_of_the_second_way_onto_its_next_axis_multiply_by_two_plus_two_i :
    secondM relayM ^ 3 = (2 + 2 * I) • (1 : Matrix Ix Ix ℂ) := by
  rw [← secondM_pow, relay_cube, secondM_smul, secondM_one]

theorem in_the_world_three_turns_of_the_first_way_are_two_plus_two_i_times_the_joint (J : Joint2) :
    turnFirst (turnFirst (turnFirst J)) = jcmul 2 2 J := by
  refine Prod.ext (Num4.ext ?_ ?_ ?_ ?_) (Num4.ext ?_ ?_ ?_ ?_) <;>
    simp [turnFirst, actFirst, cmul, nadd, jcmul] <;> ring

theorem six_turns_are_eight_times_the_common_quarter_turn :
    firstM relayM ^ 6 = (8 : ℝ) • quarterM ∧ secondM relayM ^ 6 = (8 : ℝ) • quarterM := by
  have e : ((2 : ℂ) + 2 * I) ^ 2 = 8 * I := by
    ring_nf; rw [I_sq]; ring
  have k : ∀ M : Matrix Ix Ix ℂ, M ^ 3 = (2 + 2 * I) • (1 : Matrix Ix Ix ℂ) → M ^ 6 = (8 : ℝ) • quarterM := by
    intro M hM
    have h6 : M ^ 6 = (M ^ 3) ^ 2 := by rw [← pow_mul]
    rw [h6, hM, smul_pow, one_pow, e, quarterM]
    ext i j
    simp [Matrix.one_apply]
  exact ⟨k _ three_turns_of_the_first_way_onto_its_next_axis_multiply_by_two_plus_two_i,
    k _ three_turns_of_the_second_way_onto_its_next_axis_multiply_by_two_plus_two_i⟩


/-! D. A word that runs acts on the joint by its matrix. -/

theorem a_fragment_acts_by_its_matrix {g h : Ctx} (f : Fr g h) (x : St) :
    toC (act f x).2 = fragM f *ᵥ toC x.2 := by
  cases f with
  | rd w s => simp [act, fragM]
  | mk w s => exact toC_gained w s x.2
  | turn1 => exact toC_turnFirst x.2
  | turn2 => exact toC_turnSecond x.2

theorem a_word_that_runs_acts_on_the_joint_by_its_matrix {g h : Ctx}
    (ws : APFPaper1.Continuation.Word Fr g h) (x y : St)
    (hx : APFPaper1.Continuation.Executes step ws x y) : toC y.2 = wordM ws *ᵥ toC x.2 := by
  induction ws generalizing x with
  | nil => cases hx; simp [wordM]
  | cons f ws ih =>
    obtain ⟨z, ⟨-, rfl⟩, hz⟩ := hx
    rw [ih _ hz, a_fragment_acts_by_its_matrix, wordM, mulVec_mulVec]

/-! E. Clause 4 at a place: the fragments generate every complex map of the joint. -/

theorem making_mem (w s : Bool) : makingM w s ∈ fragmentsAtAPlace :=
  ⟨(0, 0), (0, 0), .mk (0, 0) w s, rfl⟩

theorem turnFirst_mem : firstM relayM ∈ fragmentsAtAPlace := ⟨(0, 0), (1, 0), .turn1 (0, 0), rfl⟩

theorem turnSecond_mem : secondM relayM ∈ fragmentsAtAPlace := ⟨(0, 0), (0, 1), .turn2 (0, 0), rfl⟩

theorem quarter_mem : quarterM ∈ Algebra.adjoin ℝ fragmentsAtAPlace := by
  have h : quarterM = (1 / 8 : ℝ) • firstM relayM ^ 6 := by
    rw [six_turns_are_eight_times_the_common_quarter_turn.1, smul_smul]; norm_num
  rw [h]
  exact Subalgebra.smul_mem _ (Subalgebra.pow_mem _ (Algebra.subset_adjoin turnFirst_mem) 6) _

theorem complex_smul_mem (c : ℂ) {M : Matrix Ix Ix ℂ} (hM : M ∈ Algebra.adjoin ℝ fragmentsAtAPlace) :
    c • M ∈ Algebra.adjoin ℝ fragmentsAtAPlace := by
  have e : c • M = c.re • M + c.im • (quarterM * M) := by
    ext i j
    simp [quarterM, Complex.ext_iff]
    ring
  rw [e]
  exact Subalgebra.add_mem _ (Subalgebra.smul_mem _ hM _)
    (Subalgebra.smul_mem _ (Subalgebra.mul_mem _ quarter_mem hM) _)

theorem side_relay_side_ten : sideM false * relayM * sideM true = single 1 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sideM, ix, relayM, Matrix.mul_apply, single]

theorem side_relay_side_one : sideM true * relayM * sideM false = I • single 0 1 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sideM, ix, relayM, Matrix.mul_apply, single]

theorem first_unit_mem (a c : Fin 2) : firstM (single a c 1) ∈ Algebra.adjoin ℝ fragmentsAtAPlace := by
  have hP : ∀ s, firstM (sideM s) ∈ Algebra.adjoin ℝ fragmentsAtAPlace :=
    fun s => Algebra.subset_adjoin (making_mem true s)
  have hR := Algebra.subset_adjoin (R := ℝ) turnFirst_mem
  fin_cases a <;> fin_cases c
  · exact hP true
  · have e : firstM (single 0 1 1) = (-I) • (firstM (sideM true) * firstM relayM * firstM (sideM false)) := by
      rw [← firstM_mul, ← firstM_mul, side_relay_side_one, ← firstM_smul, smul_smul]; simp
    rw [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, e]
    exact complex_smul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hP true) hR) (hP false))
  · have e : firstM (single 1 0 1) = firstM (sideM false) * firstM relayM * firstM (sideM true) := by
      rw [← firstM_mul, ← firstM_mul, side_relay_side_ten]
    rw [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, e]
    exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hP false) hR) (hP true)
  · exact hP false

theorem second_unit_mem (b d : Fin 2) : secondM (single b d 1) ∈ Algebra.adjoin ℝ fragmentsAtAPlace := by
  have hP : ∀ s, secondM (sideM s) ∈ Algebra.adjoin ℝ fragmentsAtAPlace :=
    fun s => Algebra.subset_adjoin (making_mem false s)
  have hR := Algebra.subset_adjoin (R := ℝ) turnSecond_mem
  fin_cases b <;> fin_cases d
  · exact hP true
  · have e : secondM (single 0 1 1) =
        (-I) • (secondM (sideM true) * secondM relayM * secondM (sideM false)) := by
      rw [← secondM_mul, ← secondM_mul, side_relay_side_one, ← secondM_smul, smul_smul]; simp
    rw [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, e]
    exact complex_smul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hP true) hR) (hP false))
  · have e : secondM (single 1 0 1) = secondM (sideM false) * secondM relayM * secondM (sideM true) := by
      rw [← secondM_mul, ← secondM_mul, side_relay_side_ten]
    rw [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, e]
    exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hP false) hR) (hP true)
  · exact hP false

theorem unit_eq (i j : Ix) : single i j (1 : ℂ) = firstM (single i.1 j.1 1) * secondM (single i.2 j.2 1) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [firstM, secondM, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, single, Matrix.one_apply]
  obtain ⟨i1, i2⟩ := i
  obtain ⟨j1, j2⟩ := j
  by_cases h1 : i1 = a <;> by_cases h2 : i2 = b <;> by_cases h3 : j1 = c <;> by_cases h4 : j2 = d <;>
    simp [h1, h2, h3, h4, Finset.sum_ite_eq, eq_comm] <;> tauto

theorem the_fragments_at_a_place_generate_every_complex_map_of_the_joint :
    Algebra.adjoin ℝ fragmentsAtAPlace = ⊤ := by
  refine eq_top_iff.2 fun M _ => ?_
  rw [Matrix.matrix_eq_sum_single M]
  refine Subalgebra.sum_mem _ fun i _ => Subalgebra.sum_mem _ fun j _ => ?_
  rw [show single i j (M i j) = M i j • single i j (1 : ℂ) by rw [smul_single, smul_eq_mul, mul_one]]
  refine complex_smul_mem _ ?_
  rw [unit_eq]
  exact Subalgebra.mul_mem _ (first_unit_mem _ _) (second_unit_mem _ _)


/-! F. What commutes with every fragment is a complex multiple of the identity; the one world's actions at a
place commute; a way's turn and its making do not. -/

theorem what_commutes_with_every_fragment_is_a_complex_multiple_of_the_identity (M : Matrix Ix Ix ℂ)
    (hM : ∀ N ∈ fragmentsAtAPlace, Commute N M) : ∃ a b : ℝ, M = a • 1 + b • quarterM := by
  have hall : ∀ N : Matrix Ix Ix ℂ, Commute M N := fun N =>
    Algebra.commute_of_mem_adjoin_of_forall_mem_commute
      (the_fragments_at_a_place_generate_every_complex_map_of_the_joint ▸ Algebra.mem_top)
      (fun K hK => (hM K hK).symm)
  obtain ⟨z, hz⟩ := mem_range_scalar_of_commute_single (M := M) fun i j _ => (hall _).symm
  refine ⟨z.re, z.im, ?_⟩
  rw [← hz]
  ext i j
  simp [quarterM, Matrix.one_apply, Matrix.diagonal]
  split_ifs <;> simp

theorem the_common_quarter_turn_squared_is_minus_one : quarterM * quarterM = -1 := by
  rw [quarterM, smul_mul_smul_comm, one_mul, I_mul_I, neg_one_smul]

theorem each_of_the_one_worlds_actions_at_a_place_is_diagonal (M : Matrix Ix Ix ℂ)
    (hM : M ∈ oneWorldAtAPlace) : ∃ d : Ix → ℂ, M = Matrix.diagonal d := by
  rcases hM with ⟨w, s, rfl⟩ | ⟨u, rfl⟩ | rfl
  · refine ⟨fun i => (makingM w s) i i, ?_⟩
    ext ⟨a, b⟩ ⟨c, d⟩
    cases w <;> cases s <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [makingM, firstM, secondM, sideM, ix, single, Matrix.one_apply]
  · refine ⟨fun i => (pairM u) i i, ?_⟩
    ext ⟨a, b⟩ ⟨c, d⟩
    cases u <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [pairM, makingM, firstM, secondM, sideM, ix, single, Matrix.one_apply, Matrix.mul_apply,
        Fintype.sum_prod_type]
  · exact ⟨fun _ => I, by ext i j; simp [quarterM, Matrix.diagonal, Matrix.one_apply]⟩

theorem at_one_place_of_the_one_world_any_two_actions_commute (M N : Matrix Ix Ix ℂ)
    (hM : M ∈ Algebra.adjoin ℝ oneWorldAtAPlace) (hN : N ∈ Algebra.adjoin ℝ oneWorldAtAPlace) :
    Commute M N := by
  have hd : ∀ K ∈ oneWorldAtAPlace, ∀ L ∈ oneWorldAtAPlace, Commute K L := by
    intro K hK L hL
    obtain ⟨d, rfl⟩ := each_of_the_one_worlds_actions_at_a_place_is_diagonal K hK
    obtain ⟨e, rfl⟩ := each_of_the_one_worlds_actions_at_a_place_is_diagonal L hL
    show _ = _
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; funext i; exact mul_comm _ _
  have h1 : ∀ K ∈ oneWorldAtAPlace, Commute K N := fun K hK =>
    Algebra.commute_of_mem_adjoin_of_forall_mem_commute hN (hd K hK)
  exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hM fun K hK => (h1 K hK).symm).symm

theorem in_the_world_of_two_ways_at_a_place_a_ways_turn_and_its_making_do_not_commute :
    ¬ Commute (makingM true true) (firstM relayM) := by
  intro h
  have := congrFun (congrFun h.eq (0, 0)) (1, 0)
  simp [makingM, firstM, sideM, ix, relayM, single, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply] at this


/-! G. Clause 6 at a place: the adjoint for the weight form, and each fragment's adjoint among words. -/

theorem the_adjoint_for_the_weight_form_is_the_conjugate_transpose (M : Matrix Ix Ix ℂ) (u v : Ix → ℂ) :
    wform (M *ᵥ u) v = wform u (Mᴴ *ᵥ v) := by
  unfold wform
  rw [star_mulVec, ← dotProduct_mulVec]

theorem a_making_is_its_own_adjoint (w s : Bool) : (makingM w s)ᴴ = makingM w s := by
  cases w
  · show (secondM (sideM s))ᴴ = secondM (sideM s)
    rw [secondM_conjTranspose]
    congr 1
    ext i j; cases s <;> fin_cases i <;> fin_cases j <;> simp [sideM, ix, single, conjTranspose_apply]
  · show (firstM (sideM s))ᴴ = firstM (sideM s)
    rw [firstM_conjTranspose]
    congr 1
    ext i j; cases s <;> fin_cases i <;> fin_cases j <;> simp [sideM, ix, single, conjTranspose_apply]

theorem the_common_quarter_turns_adjoint_is_three_of_it : quarterMᴴ = quarterM ^ 3 := by
  have h3 : quarterM ^ 3 = -quarterM := by
    rw [pow_succ, pow_two, the_common_quarter_turn_squared_is_minus_one, neg_one_mul]
  rw [h3, quarterM, conjTranspose_smul, conjTranspose_one]
  ext i j
  simp [Matrix.one_apply]
  split_ifs <;> simp

theorem relay_adjoint : (16 : ℝ) • relayMᴴ = (8 : ℝ) • relayM ^ 2 - relayM ^ 8 := by
  have h8 : relayM ^ 8 = ((2 + 2 * I) ^ 2) • relayM ^ 2 := by
    have : relayM ^ 8 = (relayM ^ 3) ^ 2 * relayM ^ 2 := by rw [← pow_mul, ← pow_add]
    rw [this, relay_cube, smul_pow, one_pow, smul_mul_assoc, one_mul]
  rw [h8]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [relayM, sq, conjTranspose_apply, Complex.ext_iff] <;> norm_num

theorem a_turn_onto_the_next_axis_has_its_adjoint_among_words :
    (16 : ℝ) • (firstM relayM)ᴴ = (8 : ℝ) • firstM relayM ^ 2 - firstM relayM ^ 8 ∧
      (16 : ℝ) • (secondM relayM)ᴴ = (8 : ℝ) • secondM relayM ^ 2 - secondM relayM ^ 8 := by
  have r1 : ∀ (r : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ), firstM (r • A) = r • firstM A := fun r A => by
    rw [← algebraMap_smul ℂ r A, firstM_smul, algebraMap_smul]
  have r2 : ∀ (r : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ), secondM (r • A) = r • secondM A := fun r A => by
    rw [← algebraMap_smul ℂ r A, secondM_smul, algebraMap_smul]
  refine ⟨?_, ?_⟩
  · rw [firstM_conjTranspose, ← r1, relay_adjoint, firstM_sub, r1, firstM_pow, firstM_pow]
  · rw [secondM_conjTranspose, ← r2, relay_adjoint, secondM_sub, r2, secondM_pow, secondM_pow]

theorem every_adjoint_of_a_real_combination_of_words_is_one (M : Matrix Ix Ix ℂ)
    (_hM : M ∈ Algebra.adjoin ℝ fragmentsAtAPlace) : Mᴴ ∈ Algebra.adjoin ℝ fragmentsAtAPlace := by
  rw [the_fragments_at_a_place_generate_every_complex_map_of_the_joint]; exact Algebra.mem_top


/-! H. Clause 10 at a place: the makings are self-adjoint idempotents. -/

theorem a_making_is_idempotent (w s : Bool) : makingM w s * makingM w s = makingM w s := by
  have h : sideM s * sideM s = sideM s := by
    rw [sideM, single_mul_single_same, mul_one]
  cases w
  · show secondM (sideM s) * secondM (sideM s) = secondM (sideM s); rw [← secondM_mul, h]
  · show firstM (sideM s) * firstM (sideM s) = firstM (sideM s); rw [← firstM_mul, h]

theorem a_ways_two_makings_add_to_the_identity (w : Bool) : makingM w true + makingM w false = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  cases w <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [makingM, firstM, secondM, sideM, ix, single, Matrix.one_apply]

theorem the_ties_making_is_a_self_adjoint_idempotent (u : Bool) :
    (pairM u)ᴴ = pairM u ∧ pairM u * pairM u = pairM u ∧ pairM true + pairM false = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨a, b⟩ ⟨c, e⟩
    cases u <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;>
      simp [pairM, makingM, firstM, secondM, sideM, ix, single, Matrix.one_apply, Matrix.mul_apply,
        Fintype.sum_prod_type, conjTranspose_apply]
  · ext ⟨a, b⟩ ⟨c, e⟩
    cases u <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;>
      simp [pairM, makingM, firstM, secondM, sideM, ix, single, Matrix.one_apply, Matrix.mul_apply,
        Fintype.sum_prod_type]
  · ext ⟨a, b⟩ ⟨c, e⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;>
      simp [pairM, makingM, firstM, secondM, sideM, ix, single, Matrix.one_apply, Matrix.mul_apply,
        Fintype.sum_prod_type]

theorem every_self_adjoint_map_of_the_joint_is_a_real_combination_of_words (M : Matrix Ix Ix ℂ)
    (_hM : Mᴴ = M) : M ∈ Algebra.adjoin ℝ fragmentsAtAPlace := by
  rw [the_fragments_at_a_place_generate_every_complex_map_of_the_joint]; exact Algebra.mem_top


/-! I. Clause 12 at a place: a held joint gives a positive unital state. -/

theorem wform_self (u : Ix → ℂ) : wform u u = ∑ i, ((u i).re ^ 2 + (u i).im ^ 2) := by
  simp [wform, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.mul_re]
  ring

theorem the_weight_form_of_a_thing_with_itself_is_never_below_nought (u : Ix → ℂ) : 0 ≤ wform u u := by
  rw [wform_self]; exact Finset.sum_nonneg fun i _ => by positivity

theorem wform_add_right (u v v' : Ix → ℂ) : wform u (v + v') = wform u v + wform u v' := by
  simp [wform, dotProduct_add]

theorem wform_smul_right (u v : Ix → ℂ) (r : ℝ) : wform u (r • v) = r * wform u v := by
  simp [wform, dotProduct_smul]

theorem wform_sub_right (u v v' : Ix → ℂ) : wform u (v - v') = wform u v - wform u v' := by
  simp [wform, dotProduct_sub]

theorem a_self_adjoint_idempotent_is_an_effect (P : Matrix Ix Ix ℂ) (h1 : Pᴴ = P) (h2 : P * P = P) :
    IsEffectM P := by
  intro u
  have e1 : wform u (P *ᵥ u) = wform (P *ᵥ u) (P *ᵥ u) := by
    rw [the_adjoint_for_the_weight_form_is_the_conjugate_transpose, h1, mulVec_mulVec, h2]
  have e2 : wform u u - wform u (P *ᵥ u) = wform ((1 - P) *ᵥ u) ((1 - P) *ᵥ u) := by
    rw [the_adjoint_for_the_weight_form_is_the_conjugate_transpose, conjTranspose_sub, conjTranspose_one, h1,
      mulVec_mulVec, sub_mul, one_mul, mul_sub, mul_one, h2, sub_self, sub_zero, sub_mulVec, one_mulVec,
      wform_sub_right]
  refine ⟨e1 ▸ the_weight_form_of_a_thing_with_itself_is_never_below_nought _, ?_⟩
  have := the_weight_form_of_a_thing_with_itself_is_never_below_nought ((1 - P) *ᵥ u)
  linarith

theorem each_making_is_an_effect (w s : Bool) : IsEffectM (makingM w s) :=
  a_self_adjoint_idempotent_is_an_effect _ (a_making_is_its_own_adjoint w s) (a_making_is_idempotent w s)

theorem the_score_of_what_a_making_leaves (w s : Bool) (J : Joint2) :
    wform (toC J) (makingM w s *ᵥ toC J) = (jweight (gained w s J) : ℝ) := by
  rw [← toC_gained, wform_toC]
  obtain ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩ := J
  cases w <;> cases s <;>
    simp [gained, gainFirst, gainSecond, APFPaper6.MarkWorld.partOn, jweight, weight, APFSib.Score.coords8,
      Fin.sum_univ_eight] <;> ring

theorem each_held_joint_gives_a_positive_unital_state (J : Joint2) (hJ : jweight J ≠ 0) :
    ∃ ω : Matrix Ix Ix ℂ →ₗ[ℝ] ℝ,
      ω 1 = 1 ∧ (∀ M : Matrix Ix Ix ℂ, 0 ≤ ω (Mᴴ * M)) ∧
      (∀ e : Matrix Ix Ix ℂ, IsEffectM e → 0 ≤ ω e ∧ ω e ≤ 1) ∧
      (∀ w s : Bool, ω (makingM w s) = (jweight (gained w s J) : ℝ) / (jweight J : ℝ)) ∧
      ∀ M : Matrix Ix Ix ℂ, ω M = stateAt (toC J) M := by
  have hpos : 0 < wform (toC J) (toC J) := by
    rw [← jweight_eq_wform]
    have : 0 ≤ jweight J := by unfold jweight weight; positivity
    exact lt_of_le_of_ne (by exact_mod_cast this) (by exact_mod_cast (Ne.symm hJ))
  refine ⟨{ toFun := stateAt (toC J), map_add' := ?_, map_smul' := ?_ }, ?_, ?_, ?_, ?_, fun M => rfl⟩
  · intro M N
    simp only [stateAt, add_mulVec, wform_add_right, add_div]
  · intro r M
    simp only [stateAt, smul_mulVec, wform_smul_right, RingHom.id_apply, smul_eq_mul, mul_div_assoc]
  · show stateAt (toC J) 1 = 1
    rw [stateAt, one_mulVec, div_self hpos.ne']
  · intro M
    show 0 ≤ stateAt (toC J) (Mᴴ * M)
    rw [stateAt, ← mulVec_mulVec, ← the_adjoint_for_the_weight_form_is_the_conjugate_transpose]
    exact div_nonneg (the_weight_form_of_a_thing_with_itself_is_never_below_nought _) hpos.le
  · intro e he
    obtain ⟨h0, h1⟩ := he (toC J)
    show 0 ≤ stateAt (toC J) e ∧ stateAt (toC J) e ≤ 1
    rw [stateAt]
    exact ⟨div_nonneg h0 hpos.le, (div_le_one hpos).2 h1⟩
  · intro w s
    show stateAt (toC J) (makingM w s) = _
    rw [stateAt, the_score_of_what_a_making_leaves, ← jweight_eq_wform]


/-! J. With K1's ruled score read on pairs (call 34), the forced score is twice epsilon times the weight
form, so all of the above is said of it. -/

theorem with_k1_on_pairs_the_score_is_twice_epsilon_times_the_weight_form (G : Fin 8 → Fin 8 → ℝ) (eps : ℝ)
    (hS : APFSib.Score.Symm8 G) (hJ : APFSib.Score.KeptByTheCommonQuarterTurn8 G)
    (hK : APFSib.Score.K1OnPairs8 G eps) (J J' : Joint2) :
    APFSib.Score.form8 G J J' = 2 * eps * wform (toC J) (toC J') := by
  rw [(APFSib.Score.with_k1_on_pairs_the_joints_score_is_forced G eps hS hJ hK).1, wform_toC]

theorem with_k1_on_pairs_a_making_is_its_own_adjoint_for_the_score (G : Fin 8 → Fin 8 → ℝ) (eps : ℝ)
    (hS : APFSib.Score.Symm8 G) (hJ : APFSib.Score.KeptByTheCommonQuarterTurn8 G)
    (hK : APFSib.Score.K1OnPairs8 G eps) (w s : Bool) (J J' : Joint2) :
    APFSib.Score.form8 G (gained w s J) J' = APFSib.Score.form8 G J (gained w s J') := by
  rw [with_k1_on_pairs_the_score_is_twice_epsilon_times_the_weight_form G eps hS hJ hK,
    with_k1_on_pairs_the_score_is_twice_epsilon_times_the_weight_form G eps hS hJ hK, toC_gained, toC_gained,
    the_adjoint_for_the_weight_form_is_the_conjugate_transpose, a_making_is_its_own_adjoint]

theorem with_k1_on_pairs_the_state_of_a_making_is_the_scores_share (G : Fin 8 → Fin 8 → ℝ) (eps : ℝ)
    (heps : eps ≠ 0) (hS : APFSib.Score.Symm8 G) (hJ : APFSib.Score.KeptByTheCommonQuarterTurn8 G)
    (hK : APFSib.Score.K1OnPairs8 G eps) (w s : Bool) (J : Joint2) :
    stateAt (toC J) (makingM w s) =
      APFSib.Score.form8 G (gained w s J) (gained w s J) / APFSib.Score.form8 G J J := by
  rw [with_k1_on_pairs_the_score_is_twice_epsilon_times_the_weight_form G eps hS hJ hK,
    with_k1_on_pairs_the_score_is_twice_epsilon_times_the_weight_form G eps hS hJ hK, stateAt,
    the_score_of_what_a_making_leaves, ← jweight_eq_wform, ← jweight_eq_wform, mul_div_mul_left _ _
    (mul_ne_zero two_ne_zero heps)]

theorem with_k1_on_pairs_turns_keep_the_score_ticks_double_it_and_tests_share_it_out
    (G : Fin 8 → Fin 8 → ℝ) (eps : ℝ) (hS : APFSib.Score.Symm8 G)
    (hJ : APFSib.Score.KeptByTheCommonQuarterTurn8 G) (hK : APFSib.Score.K1OnPairs8 G eps) :
    (∀ (w : Bool) (g : V3 → ZMod 4) (Ψ : APFPaper6.TwoWaysGrid.JField) (p q : V3),
      APFSib.Score.form8 G (APFOne.Quarter.turnWay w g Ψ p q) (APFOne.Quarter.turnWay w g Ψ p q) =
        APFSib.Score.form8 G (Ψ p q) (Ψ p q)) ∧
    (∀ (k : Fin 3) (lnk : V3 → ZMod 4) (Ψ : APFPaper6.TwoWaysGrid.JField) (q : V3) (S : Finset V3),
      (∀ p, p ∉ S → Ψ p q = APFPaper6.TwoWaysGrid.zeroJ) →
      ∑ a ∈ S.image (APFPaper6.MarkGrid.ahead k) ∪ S.image (APFPaper6.MarkGrid.behind k),
          APFSib.Score.form8 G (APFSib.Links.tickFirstThrough k lnk Ψ a q)
            (APFSib.Links.tickFirstThrough k lnk Ψ a q) =
        2 * ∑ p ∈ S, APFSib.Score.form8 G (Ψ p q) (Ψ p q)) ∧
    (∀ J : Joint2,
      APFSib.Score.form8 G (gainFirst true J) (gainFirst true J) +
          APFSib.Score.form8 G (gainFirst false J) (gainFirst false J) =
        APFSib.Score.form8 G J J) := by
  obtain ⟨hA, hU⟩ := APFSib.Score.k1_on_pairs_holds_the_corners_apart G eps hK
  exact APFOne.Quarter.with_the_forced_score_turns_keep_it_ticks_double_it_and_tests_share_it_out G _ hS hJ hA hU

/-! K. The four clauses at a place, together. -/

theorem k2s_clauses_4_6_10_and_12_at_a_place_of_the_world_of_two_ways :
    Algebra.adjoin ℝ fragmentsAtAPlace = ⊤ ∧
    (∀ M : Matrix Ix Ix ℂ, (∀ N ∈ fragmentsAtAPlace, Commute N M) → ∃ a b : ℝ, M = a • 1 + b • quarterM) ∧
    quarterM * quarterM = -1 ∧
    (∀ (M : Matrix Ix Ix ℂ) (u v : Ix → ℂ), wform (M *ᵥ u) v = wform u (Mᴴ *ᵥ v)) ∧
    ((16 : ℝ) • (firstM relayM)ᴴ = (8 : ℝ) • firstM relayM ^ 2 - firstM relayM ^ 8 ∧
      (16 : ℝ) • (secondM relayM)ᴴ = (8 : ℝ) • secondM relayM ^ 2 - secondM relayM ^ 8) ∧
    quarterMᴴ = quarterM ^ 3 ∧
    (∀ w s : Bool, (makingM w s)ᴴ = makingM w s ∧ makingM w s * makingM w s = makingM w s) ∧
    (∀ w : Bool, makingM w true + makingM w false = 1) ∧
    (∀ M : Matrix Ix Ix ℂ, Mᴴ = M → M ∈ Algebra.adjoin ℝ fragmentsAtAPlace) ∧
    (∀ J : Joint2, jweight J ≠ 0 → ∃ ω : Matrix Ix Ix ℂ →ₗ[ℝ] ℝ,
      ω 1 = 1 ∧ (∀ M : Matrix Ix Ix ℂ, 0 ≤ ω (Mᴴ * M)) ∧
      (∀ e : Matrix Ix Ix ℂ, IsEffectM e → 0 ≤ ω e ∧ ω e ≤ 1) ∧
      (∀ w s : Bool, ω (makingM w s) = (jweight (gained w s J) : ℝ) / (jweight J : ℝ)) ∧
      ∀ M : Matrix Ix Ix ℂ, ω M = stateAt (toC J) M) :=
  ⟨the_fragments_at_a_place_generate_every_complex_map_of_the_joint,
    what_commutes_with_every_fragment_is_a_complex_multiple_of_the_identity,
    the_common_quarter_turn_squared_is_minus_one,
    the_adjoint_for_the_weight_form_is_the_conjugate_transpose,
    a_turn_onto_the_next_axis_has_its_adjoint_among_words,
    the_common_quarter_turns_adjoint_is_three_of_it,
    fun w s => ⟨a_making_is_its_own_adjoint w s, a_making_is_idempotent w s⟩,
    a_ways_two_makings_add_to_the_identity,
    every_self_adjoint_map_of_the_joint_is_a_real_combination_of_words,
    each_held_joint_gives_a_positive_unital_state⟩

end APFSib.Place
