/-
APF Foundation Ledger — private research, Sib
name: APFSib_on_K1s_ring_the_rests_span_one_plane_the_knock_is_the_quarter_turn_the_maps_commuting_with_it_are_the_Gaussian_integers_and_a_link_is_a_number_up_to_a_unit_at_each_end
title: On K1's ring the rests span one plane, the knock is the quarter turn there, the maps commuting with it are the Gaussian integers, and a link is a number up to a unit at each end
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Builder 536, item 2, layer 1, on the author's word (22:18; 22:34 "Yes"). The light clock (rows 3421 to 3425):
 `a_knock_takes_each_rest_one_on`, `at_a_rest_the_exchange_is_two_knocks`,
 `the_exchange_crosses_both_output_signs_at_each_rest`. Oriented multiplicity, a rest's reverse read as both
 outputs crossed.
status: theorems on supplied definitions and on the light clock's typed ring.
statement:
 1. On the ring, a knock takes each rest one on, and two knocks cross both of a rest's outputs (restated).
 2. Rest j reads as i to the j; a rest beside its crossing reads nought.
 3. A tally reads nought exactly when it is made of rests beside their crossings. Every Gaussian integer is read.
    So the span of the rests, a rest beside its crossing read as nothing, is the Gaussian integers: one plane.
 4. On tallies the knock moves each rest one on, and on the reading it is the quarter turn; its square is the sign
    turned.
 5. An additive map of the plane commutes with the quarter turn exactly when it is multiplication by a number, its
    value at one. The commuting maps and the Gaussian integers match one to one.
 6. Control, two copies: every two-by-two matrix of numbers commutes with the turn on both copies; the exchange of
    the copies commutes and is multiplication by no single number.
 7. A link commuting with the turn at both ends is multiplication by a number. Read with the reference rest moved
    by j quarter turns at the source and k at the target, it still commutes, its number is multiplied by i to the
    k and i to the j, and the size of its number is unchanged.
 8. The mirror turns the quarter turn backwards. An additive map that turns the quarter turn backwards (the two
    ends turning opposite ways) is exactly a number times the mirror, and such a map is multiplication by a number
    only when it is nought. A nonzero link that is multiplication by a number forces the same sense of the turn at
    both ends.
note: What is supplied: that a link and a hold's action on the span are additive; this is the Seeker's 307 warning
 and is not shown here. Statement 5 is said of one plane; statement 6 shows it fails on two. No lane. No claim that
 the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to
 K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheSpanOfK1sFourRestsTheKnockOnTalliesAndTheirGaussianReading
import Theorems.Thm_APFSib_on_K1s_ring_the_exchange_is_its_own_undoing_moves_with_both_moves_takes_each_rest_two_on_as_two_knocks_and_merges_no_futures_while_the_redraw_merges_150_and_148

set_option autoImplicit false

namespace APFSib.Commutant

open APFSib.LightClock APFSib.E4Ring

/-- 1. On K1's ring: a knock takes each rest one on, and two knocks cross both of a rest's outputs. -/
theorem on_the_ring_a_knock_takes_each_rest_one_on_and_two_cross_both_outputs (j : Fin 4) :
    knock (rest j) = rest (j + 1) ∧
    (knock (knock (rest j))).2 3 = !(rest j).2 3 ∧ (knock (knock (rest j))).2 7 = !(rest j).2 7 := by
  refine ⟨a_knock_takes_each_rest_one_on j, ?_⟩
  rw [← at_a_rest_the_exchange_is_two_knocks]
  exact the_exchange_crosses_both_output_signs_at_each_rest j

/-- 2. Rest `j` reads as `i ^ j`. -/
theorem each_rest_reads_as_i_to_its_index (j : Fin 4) :
    restReading (fun k => if k = j then 1 else 0) = turnI ^ j.val := by
  fin_cases j <;> ext <;> simp [restReading, turnI, pow_succ]

/-- 2. A rest beside its crossing reads nought. -/
theorem a_rest_beside_its_crossing_reads_nought (j : Fin 4) : restReading (restWithCrossing j) = 0 := by
  fin_cases j <;> ext <;> simp [restReading, restWithCrossing]

/-- 3. A tally reads nought exactly when it is made of rests beside their crossings. -/
theorem a_tally_reads_nought_exactly_when_it_is_made_of_rests_beside_their_crossings (t : RestTally) :
    restReading t = 0 ↔ ∃ m n : ℤ, t = m • restWithCrossing 0 + n • restWithCrossing 1 := by
  constructor
  · intro h
    have h1 : t 0 - t 2 = 0 := congrArg Zsqrtd.re h
    have h2 : t 1 - t 3 = 0 := congrArg Zsqrtd.im h
    refine ⟨t 0, t 1, ?_⟩
    funext k
    fin_cases k <;> simp [restWithCrossing] <;> omega
  · rintro ⟨m, n, rfl⟩
    rw [map_add, map_zsmul, map_zsmul, a_rest_beside_its_crossing_reads_nought,
      a_rest_beside_its_crossing_reads_nought]
    simp

/-- 3. Every Gaussian integer is the reading of some tally. -/
theorem every_gaussian_integer_is_read : Function.Surjective restReading := by
  intro z
  refine ⟨fun k => if k = 0 then z.re else if k = 1 then z.im else 0, ?_⟩
  ext <;> simp [restReading]

/-- 3. The span of the rests, a rest beside its crossing read as nothing, is the Gaussian integers. -/
theorem the_span_of_the_rests_is_the_gaussian_integers :
    Nonempty ((RestTally ⧸ restReading.ker) ≃+ GaussianInt) :=
  ⟨QuotientAddGroup.quotientKerEquivOfSurjective restReading every_gaussian_integer_is_read⟩

/-- 4. On tallies the knock moves each rest one on. -/
theorem on_tallies_the_knock_moves_each_rest_one_on (j : Fin 4) :
    knockTally (fun k => if k = j then 1 else 0) = fun k => if k = j + 1 then 1 else 0 := by
  funext k
  simp only [knockTally]
  congr 1
  exact propext ⟨fun h => by rw [← h]; abel, fun h => by rw [h]; abel⟩

/-- 4. On the reading the knock is the quarter turn. -/
theorem on_the_reading_the_knock_is_the_quarter_turn (t : RestTally) :
    restReading (knockTally t) = turnI * restReading t := by
  have e0 : ((0 : Fin 4) - 1) = 3 := by decide
  have e1 : ((1 : Fin 4) - 1) = 0 := by decide
  have e2 : ((2 : Fin 4) - 1) = 1 := by decide
  have e3 : ((3 : Fin 4) - 1) = 2 := by decide
  ext <;> simp [restReading, knockTally, turnI, e0, e2, e3]

/-- 4. The quarter turn twice is the sign turned. -/
theorem the_quarter_turn_twice_is_the_sign_turned : turnI * turnI = -1 := by
  ext <;> simp [turnI]

/-- 5. A map commutes with the quarter turn exactly when it is multiplication by its value at one. -/
theorem a_map_commutes_with_the_quarter_turn_exactly_when_it_is_multiplication_by_a_number
    (f : GaussianInt →+ GaussianInt) :
    (∀ z, f (turnI * z) = turnI * f z) ↔ ∀ z, f z = f 1 * z := by
  constructor
  · intro h z
    have hz : z = z.re • (1 : GaussianInt) + z.im • turnI := by ext <;> simp [turnI]
    have hi : f turnI = turnI * f 1 := by simpa using h 1
    conv_lhs => rw [hz]
    rw [map_add, map_zsmul, map_zsmul, hi]
    conv_rhs => rw [hz]
    simp only [zsmul_eq_mul]
    ring
  · intro h z
    rw [h (turnI * z), h z]
    ring

/-- 5. The commuting maps and the Gaussian integers match one to one. -/
theorem the_maps_commuting_with_the_quarter_turn_are_the_gaussian_integers :
    (∀ c : GaussianInt, ∀ z, AddMonoidHom.mulLeft c (turnI * z) = turnI * AddMonoidHom.mulLeft c z) ∧
    Function.Injective (fun c : GaussianInt => AddMonoidHom.mulLeft c) ∧
    ∀ f : GaussianInt →+ GaussianInt, (∀ z, f (turnI * z) = turnI * f z) →
      ∃! c : GaussianInt, f = AddMonoidHom.mulLeft c := by
  refine ⟨fun c z => by simp only [AddMonoidHom.coe_mulLeft]; ring, ?_, ?_⟩
  · intro c d h
    simpa using congrArg (fun g : GaussianInt →+ GaussianInt => g 1) h
  · intro f hf
    have h := (a_map_commutes_with_the_quarter_turn_exactly_when_it_is_multiplication_by_a_number f).1 hf
    refine ⟨f 1, ?_, ?_⟩
    · exact AddMonoidHom.ext fun z => by rw [h z]; simp
    · intro c hc
      simpa using (congrArg (fun g : GaussianInt →+ GaussianInt => g 1) hc).symm

/-- 6. Control, two copies: every two-by-two matrix of numbers commutes with the turn on both copies. -/
theorem every_two_by_two_matrix_of_numbers_commutes_with_the_turn_on_two_copies (a b c d : GaussianInt)
    (p : TwoCopies) :
    (fun q : TwoCopies => (a * q.1 + b * q.2, c * q.1 + d * q.2)) (diagTurn p) =
      diagTurn ((fun q : TwoCopies => (a * q.1 + b * q.2, c * q.1 + d * q.2)) p) := by
  simp only [diagTurn, Prod.mk.injEq]
  constructor <;> ring

/-- 6. Control, two copies: the exchange of the copies commutes with the turn and is no single number. -/
theorem with_two_copies_the_exchange_commutes_and_is_no_single_number :
    (∀ p, swapCopies (diagTurn p) = diagTurn (swapCopies p)) ∧
    ¬ ∃ c : GaussianInt, ∀ p : TwoCopies, swapCopies p = (c * p.1, c * p.2) := by
  refine ⟨fun p => rfl, ?_⟩
  rintro ⟨c, hc⟩
  have h := hc (1, 0)
  simp only [swapCopies, mul_one, mul_zero, Prod.mk.injEq] at h
  exact one_ne_zero h.2

/-- 7. A link that commutes with the turn at both ends, re-read with the references moved by `j` quarter turns at
the source and `k` at the target, still commutes, and its number is multiplied by `i ^ k` and `i ^ j`. -/
theorem a_reread_link_still_commutes_and_its_number_takes_a_unit_from_each_end (L : GaussianInt →+ GaussianInt)
    (hL : ∀ z, L (turnI * z) = turnI * L z) (j k : ℕ) :
    (∀ z, reread (turnI ^ j) (turnI ^ k) L (turnI * z) = turnI * reread (turnI ^ j) (turnI ^ k) L z) ∧
    reread (turnI ^ j) (turnI ^ k) L 1 = turnI ^ k * L 1 * turnI ^ j := by
  have h := (a_map_commutes_with_the_quarter_turn_exactly_when_it_is_multiplication_by_a_number L).1 hL
  refine ⟨fun z => ?_, ?_⟩
  · simp only [reread, AddMonoidHom.coe_comp, AddMonoidHom.coe_mulLeft, Function.comp_apply]
    rw [h (turnI ^ j * (turnI * z)), h (turnI ^ j * z)]
    ring
  · simp only [reread, AddMonoidHom.coe_comp, AddMonoidHom.coe_mulLeft, Function.comp_apply, mul_one]
    rw [h]
    ring

/-- 7. The size of a link's number is unchanged by moving the references. -/
theorem the_size_of_a_links_number_does_not_depend_on_the_references (c : GaussianInt) (j k : ℕ) :
    Zsqrtd.norm (turnI ^ k * c * turnI ^ j) = Zsqrtd.norm c := by
  have h1 : Zsqrtd.norm turnI = 1 := by simp [turnI, Zsqrtd.norm]
  have hp : ∀ n : ℕ, Zsqrtd.norm (turnI ^ n) = 1 := by
    intro n
    induction n with
    | zero => simp [Zsqrtd.norm]
    | succ n ih => rw [pow_succ, Zsqrtd.norm_mul, ih, h1, one_mul]
  rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul, hp, hp, one_mul, mul_one]

/-- 8. The mirror turns the quarter turn backwards. -/
theorem the_mirror_turns_the_quarter_turn_backwards (z : GaussianInt) :
    mirrorMap (turnI * z) = -(turnI * mirrorMap z) := by
  ext <;> simp [mirrorMap, turnI]

/-- 8. A map turning the quarter turn backwards is exactly a number times the mirror. -/
theorem a_map_turning_the_quarter_turn_backwards_is_a_number_times_the_mirror (f : GaussianInt →+ GaussianInt) :
    (∀ z, f (turnI * z) = -(turnI * f z)) ↔ ∀ z, f z = f 1 * mirrorMap z := by
  constructor
  · intro h z
    have hz : z = z.re • (1 : GaussianInt) + z.im • turnI := by ext <;> simp [turnI]
    have hi : f turnI = -(turnI * f 1) := by simpa using h 1
    have hm : mirrorMap z = z.re • (1 : GaussianInt) - z.im • turnI := by ext <;> simp [mirrorMap, turnI]
    conv_lhs => rw [hz]
    rw [map_add, map_zsmul, map_zsmul, hi, hm]
    simp only [zsmul_eq_mul]
    ring
  · intro h z
    rw [h (turnI * z), h z, the_mirror_turns_the_quarter_turn_backwards]
    ring

/-- 8. Between ends that turn opposite ways, a link that is multiplication by a number is nought. -/
theorem between_opposite_senses_a_link_that_multiplies_is_nought (c : GaussianInt)
    (h : ∀ z, c * (turnI * z) = -(turnI * (c * z))) : c = 0 := by
  have h1 := h 1
  rw [mul_one, mul_one] at h1
  have h2 : (2 * turnI) * c = 0 := by
    rw [show (2 * turnI) * c = c * turnI + turnI * c by ring, h1]
    ring
  have hne : (2 * turnI : GaussianInt) ≠ 0 := by
    intro e
    have := congrArg Zsqrtd.im e
    simp [turnI] at this
  exact (mul_eq_zero.1 h2).resolve_left hne

/-- 8. A nonzero link that is multiplication by a number forces the same sense of the turn at both ends. -/
theorem a_nonzero_link_that_multiplies_forces_the_same_sense_at_both_ends (c sB : GaussianInt) (hc : c ≠ 0)
    (h : ∀ z, c * (turnI * z) = sB * (c * z)) : sB = turnI := by
  have h1 := h 1
  rw [mul_one, mul_one] at h1
  have h2 : (turnI - sB) * c = 0 := by
    rw [show (turnI - sB) * c = c * turnI - sB * c by ring, h1]
    ring
  exact (sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hc)).symm

end APFSib.Commutant
