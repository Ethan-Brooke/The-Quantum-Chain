/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-27; not gated, not reviewed)
name: APFSib_K2_clause_7_a_at_a_place_the_record_shares_of_sixteen_completed_contexts_tell_held_joints_apart_exactly_up_to_a_complex_multiple
title: K2's clause 7 part (a) at one place, in the world of two ways at a place. Each of sixteen completed contexts (the second way turned, the first way turned, then a making by each way) is a word of the world ending in two makings, as call 35 reads an action at a place; every product of two of a held joint's four numbers is written from the weights those contexts leave; so two held joints have the same record share under every one of them exactly when one is a complex multiple of the other. The common quarter turn of a held joint is told apart by none of them
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 10:29 Pacific: "proceed", to this seat's next step, clause 7
 part (a) (NOTE_from_Sib_K2_clause_8_…_2026-11-27, §3); 10:12 Pacific, call 35. Paper 5 Supplement v7.33,
 lines 932 to 941 ("Exact APF burden"). This seat's K2 file at a place and its clause 8 file, used as they stand.
status: Every statement is about SUPPLIED data: the world of two ways at a place and its joint read as four
 complex numbers. Nothing is derived from the inputs. Nothing here says a record share is a probability.
statement: in words.
 A. The four one-way pieces are the making with the axis, the making against it, and the making with the axis
    read through one turn and through two. Each unit of one way is written from them.
 B. A completed context read back on itself is a piece of the first way times a piece of the second. Words of
    the world have matrices that multiply when words are joined; turns of either way are words; so each of the
    sixteen completed contexts is a word of the world ending in a making by each way.
 C. Each unit of the joint is written from the sixteen pieces. What a map read back on itself scores on a held
    joint is a whole weight. So every product of the conjugate of one of a held joint's four numbers with
    another is written from the weights the sixteen completed contexts leave.
 D. Two held joints with the same record share under all sixteen have the same products over their weights,
    and so one is a complex multiple of the other. A complex multiple (not nought) has the same share under every
    map. So two held joints of weight other than nought have the same record share under all sixteen exactly
    when one is a complex multiple of the other. The common quarter turn of a held joint is one such multiple.
 E. The clause together.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K2, or clause 7, is discharged: part (b) is not typed, and this is said of one
 place of a supplied world, a finite fragment. Whether a completed context can run at a given state, each making's
 side open, is the world's own condition and is not typed here.
-/
import Theorems.Thm_APFSib_K2_clause_8_at_a_place_the_two_ended_score_separates_every_map_the_one_ended_score_exactly_the_self_adjoint_ones_with_K4_and_K5_at_a_place
import Definitions.Def_APFSib_CompletedContextsAtAPlaceTurnsThenMakingsAndTheirRecordShares

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.TwoWays Matrix Complex

namespace APFSib.Place

/-! A. The pieces and the units of one way. -/

theorem hOne_zero : hOne 0 = single 0 0 1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [hOne, oneIdx, sideM, ix, single]

theorem hOne_one : hOne 1 = single 1 1 1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [hOne, oneIdx, sideM, ix, single]

theorem hOne_two : hOne 2 = Matrix.of ![![1, I], ![-I, 1]] := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [hOne, oneIdx, sideM, ix, single, relayM, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]

theorem hOne_three : hOne 3 = Matrix.of ![![2, 2], ![2, 2]] := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [hOne, oneIdx, sideM, ix, single, relayM, sq, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply,
      Complex.ext_iff] <;> norm_num

theorem a_unit_of_one_way_from_the_four_pieces (a b : Fin 2) :
    single a b (1 : ℂ) = ∑ i, zc a b i • hOne i := by
  rw [Fin.sum_univ_four, hOne_zero, hOne_one, hOne_two, hOne_three]
  ext c d
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.single_apply, smul_eq_mul]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [zc, Complex.ext_iff] <;> norm_num


/-! B. Each completed context read back on itself is a piece of each way, and is a word of the world. -/

theorem firstM_add (A B : Matrix (Fin 2) (Fin 2) ℂ) : firstM (A + B) = firstM A + firstM B := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp [firstM, add_mul]

theorem secondM_add (A B : Matrix (Fin 2) (Fin 2) ℂ) : secondM (A + B) = secondM A + secondM B := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp [secondM, mul_add]

theorem hOne_eq (i : Fin 4) :
    (sideM (oneIdx i).2 * relayM ^ (oneIdx i).1)ᴴ * (sideM (oneIdx i).2 * relayM ^ (oneIdx i).1) = hOne i := by
  have hs : ∀ s, (sideM s)ᴴ = sideM s ∧ sideM s * sideM s = sideM s := fun s => by
    refine ⟨?_, by rw [sideM, single_mul_single_same, mul_one]⟩
    ext a b; cases s <;> fin_cases a <;> fin_cases b <;> simp [sideM, ix, single, conjTranspose_apply]
  rw [conjTranspose_mul, (hs _).1, hOne, mul_assoc, ← mul_assoc (sideM _), (hs _).2, mul_assoc]

theorem a_completed_context_read_back_on_itself_is_a_piece_of_each_way (i j : Fin 4) :
    (ctxM i j)ᴴ * ctxM i j = firstM (hOne i) * secondM (hOne j) := by
  set A := sideM (oneIdx i).2 * relayM ^ (oneIdx i).1
  set B := sideM (oneIdx j).2 * relayM ^ (oneIdx j).1
  have e : ctxM i j = firstM A * secondM B := by
    simp only [ctxM, makingM, A, B, firstM_mul, secondM_mul]
    rw [mul_assoc (firstM _) (secondM _) (firstM _), ← (the_two_ways_maps_commute _ _).eq, ← mul_assoc,
      mul_assoc]
  rw [e, conjTranspose_mul, firstM_conjTranspose, secondM_conjTranspose, mul_assoc, ← mul_assoc (firstM Aᴴ),
    ← firstM_mul, ← mul_assoc, ← (the_two_ways_maps_commute _ _).eq, mul_assoc, ← secondM_mul, hOne_eq, hOne_eq]

theorem wordM_append {g h k : Ctx} (w : APFPaper1.Continuation.Word Fr g h)
    (u : APFPaper1.Continuation.Word Fr h k) : wordM (w.append u) = wordM u * wordM w := by
  induction w with
  | nil => simp [APFPaper1.Continuation.Word.append, wordM]
  | cons f w ih => simp [APFPaper1.Continuation.Word.append, wordM, ih, mul_assoc]

theorem turns_of_the_first_way_are_a_word (n : ℕ) (c : Ctx) :
    ∃ (h : Ctx) (ws : APFPaper1.Continuation.Word Fr c h), wordM ws = firstM relayM ^ n := by
  induction n generalizing c with
  | zero => exact ⟨c, .nil c, rfl⟩
  | succ n ih =>
    obtain ⟨h, ws, hw⟩ := ih (c.1 + 1, c.2)
    exact ⟨h, .cons (.turn1 c) ws, by rw [wordM, hw, fragM, pow_succ]⟩

theorem turns_of_the_second_way_are_a_word (n : ℕ) (c : Ctx) :
    ∃ (h : Ctx) (ws : APFPaper1.Continuation.Word Fr c h), wordM ws = secondM relayM ^ n := by
  induction n generalizing c with
  | zero => exact ⟨c, .nil c, rfl⟩
  | succ n ih =>
    obtain ⟨h, ws, hw⟩ := ih (c.1, c.2 + 1)
    exact ⟨h, .cons (.turn2 c) ws, by rw [wordM, hw, fragM, pow_succ]⟩

theorem each_completed_context_is_a_word_of_the_world_ending_in_two_makings (i j : Fin 4) (c : Ctx) :
    ∃ (h : Ctx) (ws : APFPaper1.Continuation.Word Fr c h), wordM ws = ctxM i j := by
  obtain ⟨h1, w1, e1⟩ := turns_of_the_second_way_are_a_word (oneIdx j).1 c
  obtain ⟨h2, w2, e2⟩ := turns_of_the_first_way_are_a_word (oneIdx i).1 h1
  refine ⟨h2, (w1.append w2).append ((APFPaper1.Continuation.Word.single (.mk h2 false (oneIdx j).2)).append
    (APFPaper1.Continuation.Word.single (.mk h2 true (oneIdx i).2))), ?_⟩
  simp only [wordM_append, e1, e2, APFPaper1.Continuation.Word.single, wordM, fragM, one_mul, ctxM, firstM_pow,
    secondM_pow]
  simp only [← mul_assoc]


/-! C. Every product of two of a held joint's four numbers is written from the record weights of the sixteen
completed contexts. -/

theorem firstM_sum (f : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) : firstM (∑ i, f i) = ∑ i, firstM (f i) := by
  simp [Fin.sum_univ_four, firstM_add]

theorem secondM_sum (f : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) : secondM (∑ i, f i) = ∑ i, secondM (f i) := by
  simp [Fin.sum_univ_four, secondM_add]

theorem a_unit_of_the_joint_from_the_sixteen_pieces (c d : Ix) :
    single c d (1 : ℂ) =
      ∑ i, ∑ j, (zc c.1 d.1 i * zc c.2 d.2 j) • (firstM (hOne i) * secondM (hOne j)) := by
  rw [unit_eq, a_unit_of_one_way_from_the_four_pieces, a_unit_of_one_way_from_the_four_pieces, firstM_sum,
    secondM_sum, Fintype.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [firstM_smul, secondM_smul, smul_mul_smul_comm]

theorem what_a_map_read_back_on_itself_scores_is_a_whole_weight (M : Matrix Ix Ix ℂ) (ψ : Ix → ℂ) :
    star ψ ⬝ᵥ ((Mᴴ * M) *ᵥ ψ) = (wform (M *ᵥ ψ) (M *ᵥ ψ) : ℂ) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
  apply Complex.ext
  · simp [wform]
  · simp only [Complex.ofReal_im]
    simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.mul_im]
    ring

theorem every_product_of_two_of_a_joints_numbers_is_written_from_the_record_weights (ψ : Ix → ℂ) (c d : Ix) :
    star (ψ c) * ψ d =
      ∑ i, ∑ j, (zc c.1 d.1 i * zc c.2 d.2 j) * (wform (ctxM i j *ᵥ ψ) (ctxM i j *ᵥ ψ) : ℂ) := by
  have e : star (ψ c) * ψ d = star ψ ⬝ᵥ (single c d (1 : ℂ) *ᵥ ψ) := by
    rw [single_mulVec]
    simp [dotProduct, Function.update_apply, Finset.sum_ite_eq']
  rw [e, a_unit_of_the_joint_from_the_sixteen_pieces, sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, ← a_completed_context_read_back_on_itself_is_a_piece_of_each_way,
    what_a_map_read_back_on_itself_scores_is_a_whole_weight]


/-! D. Record shares tell held joints apart exactly up to a complex multiple. -/

theorem equal_record_shares_give_equal_products_over_the_weight (ψ φ : Ix → ℂ)
    (h : ∀ i j, recShare ψ i j = recShare φ i j) (c d : Ix) :
    star (ψ c) * ψ d / (wform ψ ψ : ℂ) = star (φ c) * φ d / (wform φ φ : ℂ) := by
  rw [every_product_of_two_of_a_joints_numbers_is_written_from_the_record_weights,
    every_product_of_two_of_a_joints_numbers_is_written_from_the_record_weights, div_eq_mul_inv, div_eq_mul_inv,
    Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have key : (wform (ctxM i j *ᵥ ψ) (ctxM i j *ᵥ ψ) : ℂ) * (wform ψ ψ : ℂ)⁻¹ =
      (wform (ctxM i j *ᵥ φ) (ctxM i j *ᵥ φ) : ℂ) * (wform φ φ : ℂ)⁻¹ := by
    have := h i j
    unfold recShare at this
    rw [div_eq_mul_inv, div_eq_mul_inv] at this
    exact_mod_cast this
  rw [mul_assoc (zc c.1 d.1 i * zc c.2 d.2 j), mul_assoc (zc c.1 d.1 i * zc c.2 d.2 j), key]

theorem equal_products_over_the_weight_give_a_complex_multiple (ψ φ : Ix → ℂ)
    (hψ : wform ψ ψ ≠ 0) (hφ : wform φ φ ≠ 0)
    (h : ∀ c d, star (ψ c) * ψ d / (wform ψ ψ : ℂ) = star (φ c) * φ d / (wform φ φ : ℂ)) :
    ∃ κ : ℂ, φ = κ • ψ := by
  obtain ⟨c, hc⟩ : ∃ c, ψ c ≠ 0 := by
    by_contra hne
    push Not at hne
    apply hψ
    rw [wform_self]
    simp [hne]
  have hnψ : (wform ψ ψ : ℂ) ≠ 0 := by exact_mod_cast hψ
  have hnφ : (wform φ φ : ℂ) ≠ 0 := by exact_mod_cast hφ
  have hφc : φ c ≠ 0 := by
    intro h0
    have hcc := h c c
    rw [h0, mul_zero, zero_div, div_eq_zero_iff] at hcc
    rcases hcc with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · exact hc (star_eq_zero.1 h2)
      · exact hc h2
    · exact hnψ h1
  have hsφ : star (φ c) ≠ 0 := fun h0 => hφc (star_eq_zero.1 h0)
  refine ⟨star (ψ c) * (wform φ φ : ℂ) / (star (φ c) * (wform ψ ψ : ℂ)), ?_⟩
  funext d
  have hcd := h c d
  rw [div_eq_div_iff hnψ hnφ] at hcd
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hsφ hnψ)]
  have e : φ d * (star (φ c) * (wform ψ ψ : ℂ)) = star (φ c) * φ d * (wform ψ ψ : ℂ) := by ring
  rw [e, ← hcd]
  ring

theorem wform_smul_smul (κ : ℂ) (u v : Ix → ℂ) : wform (κ • u) (κ • v) = Complex.normSq κ * wform u v := by
  simp [wform, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im,
    Complex.normSq_apply]
  ring

theorem a_complex_multiple_has_the_same_share_under_every_map (ψ : Ix → ℂ) (κ : ℂ) (hκ : κ ≠ 0)
    (M : Matrix Ix Ix ℂ) :
    wform (M *ᵥ (κ • ψ)) (M *ᵥ (κ • ψ)) / wform (κ • ψ) (κ • ψ) = wform (M *ᵥ ψ) (M *ᵥ ψ) / wform ψ ψ := by
  rw [mulVec_smul, wform_smul_smul, wform_smul_smul, mul_div_mul_left _ _ (Complex.normSq_pos.2 hκ).ne']

theorem record_shares_tell_held_joints_apart_exactly_up_to_a_complex_multiple (J J' : Joint2)
    (hJ : jweight J ≠ 0) (hJ' : jweight J' ≠ 0) :
    (∀ i j, recShare (toC J) i j = recShare (toC J') i j) ↔ ∃ κ : ℂ, toC J' = κ • toC J := by
  have h1 : wform (toC J) (toC J) ≠ 0 := by rw [← jweight_eq_wform]; exact_mod_cast hJ
  have h2 : wform (toC J') (toC J') ≠ 0 := by rw [← jweight_eq_wform]; exact_mod_cast hJ'
  constructor
  · intro h
    exact equal_products_over_the_weight_give_a_complex_multiple _ _ h1 h2
      (equal_record_shares_give_equal_products_over_the_weight _ _ h)
  · rintro ⟨κ, hκ⟩ i j
    have hκ0 : κ ≠ 0 := by
      rintro rfl
      apply h2
      rw [hκ, zero_smul]
      simp [wform]
    rw [recShare, recShare, hκ, a_complex_multiple_has_the_same_share_under_every_map _ _ hκ0]


theorem the_common_quarter_turn_of_a_held_joint_is_told_apart_by_no_completed_context (J : Joint2)
    (i j : Fin 4) : recShare (toC (jquarter J)) i j = recShare (toC J) i j := by
  rw [toC_jquarter, quarterM, smul_mulVec, one_mulVec, recShare, recShare,
    a_complex_multiple_has_the_same_share_under_every_map _ _ I_ne_zero]

/-! E. Clause 7 part (a) at a place, together. -/

theorem k2s_clause_7_part_a_at_a_place_of_the_world_of_two_ways :
    (∀ (i j : Fin 4) (c : Ctx), ∃ (h : Ctx) (ws : APFPaper1.Continuation.Word Fr c h), wordM ws = ctxM i j) ∧
    (∀ (ψ : Ix → ℂ) (c d : Ix), star (ψ c) * ψ d =
      ∑ i, ∑ j, (zc c.1 d.1 i * zc c.2 d.2 j) * (wform (ctxM i j *ᵥ ψ) (ctxM i j *ᵥ ψ) : ℂ)) ∧
    (∀ J J' : Joint2, jweight J ≠ 0 → jweight J' ≠ 0 →
      ((∀ i j, recShare (toC J) i j = recShare (toC J') i j) ↔ ∃ κ : ℂ, toC J' = κ • toC J)) ∧
    (∀ (J : Joint2) (i j : Fin 4), recShare (toC (jquarter J)) i j = recShare (toC J) i j) :=
  ⟨each_completed_context_is_a_word_of_the_world_ending_in_two_makings,
    every_product_of_two_of_a_joints_numbers_is_written_from_the_record_weights,
    record_shares_tell_held_joints_apart_exactly_up_to_a_complex_multiple,
    the_common_quarter_turn_of_a_held_joint_is_told_apart_by_no_completed_context⟩

end APFSib.Place
