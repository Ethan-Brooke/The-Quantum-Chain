/-
APF Foundation Ledger — theorem node (session EthanBrooke-01WrrBvu, the builder, 2026-12-21; research, record 196)
name: APFBuilder_the_horizon_end_on_the_B06_tariff_with_Paper_41s_area_reading_the_count_is_the_floor_of_A_over_four_Planck_areas_and_a_homogenized_saturated_ceiling_is_perfect_symmetry
title: The horizon end on B06's tariff: with Paper 41's area reading the record count is at most the floor of A over
 four Planck areas, and a homogenized saturated ceiling is perfect symmetry
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author to this seat, 2026-12-21 13:26 Pacific: "Yes - also, homogenized is the perfect symmetry regime.
 That's the perfect organization of distinction that is accomplished by the singularity", answering this seat's
 question of 13:24, whether to type Paper 41's area bridge as the horizon end on B06's tariff; and 13:27: "See
 authors note in paper 0". Paper 0 v6.3.2, Author's Note, section 1.1, "Perfect symmetry and the real void": at the
 centre "everything that ever fell in has been homogenized down to the same shared symmetry", "There are no
 distinctions left to maintain"; perfect symmetry and the real void "are kinds of zero"; "One is a zero of activity
 at a maximum of being; the other is a zero of being". Paper 41 v0.11, Theorem 4.1 (one enforcement commitment on
 one cell of area l_P^2 = hbar G / c^3, at [P | dimensional uniqueness + conventional normalization]) and Lemma 3.1
 (a closed horizon record discharges four independent commitments). Used: row 330's forms, row 3745 (the score),
 row 3746 (the ceiling and saturation) and row 3747 (the two zeros and the homogenized step).
status: RESEARCH. Theorems on row 330's forms and rows 3745 to 3747; no definitions.
statement: A step g keeps the records keeps g; the record r is of the distinctions of r; the bill is row 330's cost.
 Homogenized: every kept record is of every member. Saturated: C less the bill is under epsilon.
 1. Perfect symmetry of the records: where every kept record is of some member, the step is homogenized exactly
    when every permutation of the members carries each kept record's family to itself.
 2. Perfect symmetry of the table: at a homogenized step K1's score is unchanged by every permutation of the
    members.
 3. At saturation no new record fits: a set that is not already kept, joined to the kept set, costs more than C.
    So every step whose join fits keeps only records already kept.
 4. The perfect symmetry regime at the ceiling: at a homogenized saturated step with two members, under row 330's
    typing of sentence 6, no member is drawn alone, no member's own record fits, K1 tells no member apart, and K1's
    score is unchanged by every permutation of the members.
 5. The horizon count: with C the area A over l_P^2 times one quantum and each record priced at four quanta, C over
    the price is A over four l_P^2.
 6. The horizon ceiling: the number of kept records is at most the floor of A over four l_P^2.
 7. The horizon saturates exactly at that count.
 8. Below one record: with C under the price, a step whose bill is at most C keeps nothing; with the area reading,
    a horizon smaller than four l_P^2 keeps no record.
 9. Row 330's control as a horizon of area four l_P^2: the count is one, and its ceiling step, the tie's record
    alone, is homogenized and symmetric under every permutation of the two members.
note: Item 1 gives "homogenized" a symmetry form: on a step whose kept records are each of some member, homogenized
 is the same as every kept record being carried to itself by every permutation of the members. The author's
 identification of 13:26, that the homogenized ceiling is the perfect symmetry regime, is a reading the author
 makes; items 1, 2 and 4 type what it asserts of the records and of K1 on B06's tariff. At the saturated ceiling
 no new record fits (3), which is the Author's Note's "zero of activity", read on the ledger: every step that
 fits records nothing new. Its "maximum of being" is the full count (6, 7). Item 8 is the ledger's shadow of the
 "zero of being": a capacity under one record's price holds no record; the real void of the Author's Note, with
 no possibility space at all, is not expressible here. The area reading of C (one quantum per l_P^2 cell) and the
 price of four quanta per horizon record are Paper 41's, taken here as hypotheses, not derived; Paper 41 carries
 them at [P | dimensional uniqueness + conventional normalization] and [P_structural]. This file does not type a
 singularity, a black hole, its interior, horizon equipartition, the export or exit of Paper 41's trajectory, or
 the turnover; it does not show that the homogenized ceiling is attained by an admissible protocol, or that
 saturation forces homogenization. No count change is claimed. No lane. No claim that the transfer is forced, that
 the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses,
 is discharged.
-/
import Theorems.Thm_APFBuilder_the_two_zeros_on_the_B06_tariff_the_floor_keeps_no_record_the_ceiling_keeps_only_joint_records_both_draw_nothing_alone_and_a_homogenized_ceiling_tells_no_member_apart
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace APFBuilder.HorizonEnd

open APFPaper5.K1 APFB06.FormsAtRevision1128 APFBuilder.OccupantFirstK1 APFBuilder.VoidToSaturation
  APFBuilder.TwoZeros

/-- 1. **Perfect symmetry of the records.** Where every kept record is of some member, the step is homogenized
exactly when every permutation of the members carries each kept record's family to itself. -/
theorem homogenized_iff_every_kept_record_is_symmetric {D Rec : Type*} [Fintype D] [DecidableEq D]
    (of : Rec → Finset D) (K : Finset Rec) (hne : ∀ r ∈ K, (of r).Nonempty) :
    (∀ r ∈ K, of r = Finset.univ) ↔ ∀ r ∈ K, ∀ σ : Equiv.Perm D, (of r).map σ.toEmbedding = of r := by
  constructor
  · intro h r hr σ
    rw [h r hr]
    exact Finset.map_univ_equiv σ
  · intro h r hr
    obtain ⟨d, hd⟩ := hne r hr
    rw [Finset.eq_univ_iff_forall]
    intro e
    have hmem : (Equiv.swap d e).toEmbedding d ∈ (of r).map (Equiv.swap d e).toEmbedding :=
      Finset.mem_map_of_mem _ hd
    rw [h r hr (Equiv.swap d e)] at hmem
    simpa using hmem

/-- 2. **Perfect symmetry of the table.** At a homogenized step K1's score is unchanged by every permutation of
the members. -/
theorem a_homogenized_table_is_symmetric {D Rec G : Type*} [Fintype D] [DecidableEq D] [Fintype Rec]
    [DecidableEq Rec] (eps : ℚ) (keeps : G → Finset Rec) (g : G) (of : Rec → Finset D)
    (hhom : ∀ r ∈ keeps g, of r = Finset.univ) (joint : Rec → Bool) (σ : Equiv.Perm D) (i j : D) :
    partyScore (fun a => if a ∈ keeps g then (eps : ℝ) else 0)
        (keepsB (fun d a => decide (d ∈ of a)) joint) (σ i) (σ j) =
      partyScore (fun a => if a ∈ keeps g then (eps : ℝ) else 0)
        (keepsB (fun d a => decide (d ∈ of a)) joint) i j := by
  rw [a_homogenized_step_scores_every_pair_alike eps keeps g of hhom joint,
    a_homogenized_step_scores_every_pair_alike eps keeps g of hhom joint]

/-- 3. **At saturation no new record fits.** A set that is not already kept, joined to the kept set, costs more
than C. -/
theorem at_saturation_no_new_record_fits {Rec G : Type*} [DecidableEq Rec] (eps : ℚ) (C : ℝ)
    (keeps : G → Finset Rec) (g : G) (hsat : C - ((cost eps keeps g : ℚ) : ℝ) < eps) (K' : Finset Rec)
    (hK' : ¬ K' ⊆ keeps g) (heps : PaysEpsilon eps) :
    C < (eps : ℝ) * (keeps g ∪ K').card := by
  have hpos : (0 : ℝ) < eps := by exact_mod_cast heps
  obtain ⟨r, hrK', hrK⟩ := Finset.not_subset.1 hK'
  have hsub : insert r (keeps g) ⊆ keeps g ∪ K' := by
    intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact Finset.mem_union_right _ hrK'
    · exact Finset.mem_union_left _ hx
  have hcard : (keeps g).card + 1 ≤ (keeps g ∪ K').card := by
    rw [← Finset.card_insert_of_notMem hrK]
    exact Finset.card_le_card hsub
  have hcardR : ((keeps g).card : ℝ) + 1 ≤ ((keeps g ∪ K').card : ℝ) := by exact_mod_cast hcard
  rw [the_bill_in_the_reals] at hsat
  nlinarith

/-- 3. So every step whose join fits keeps only records already kept. -/
theorem at_saturation_a_step_that_fits_records_nothing_new {Rec G : Type*} [DecidableEq Rec] (eps : ℚ)
    (heps : PaysEpsilon eps) (C : ℝ) (keeps : G → Finset Rec) (g g' : G)
    (hsat : C - ((cost eps keeps g : ℚ) : ℝ) < eps) (hfit : (eps : ℝ) * (keeps g ∪ keeps g').card ≤ C) :
    keeps g' ⊆ keeps g := by
  by_contra h
  have := at_saturation_no_new_record_fits eps C keeps g hsat (keeps g') h heps
  linarith

/-- 4. **The perfect symmetry regime at the ceiling.** At a homogenized saturated step with two members, under
row 330's typing of sentence 6: no member is drawn alone, no member's own record fits, K1 tells no member apart,
and K1's score is unchanged by every permutation of the members. -/
theorem the_perfect_symmetry_regime_at_the_ceiling {D Rec G : Type*} [Fintype D] [DecidableEq D] [Fintype Rec]
    [DecidableEq Rec] (eps : ℚ) (heps : PaysEpsilon eps) (C : ℝ) (recOf : D → Rec) (of : Rec → Finset D)
    (hfam : EveryRecordIsOfAFamily recOf of) (keeps : G → Finset Rec) (g : G)
    (hhom : ∀ r ∈ keeps g, of r = Finset.univ) (hsat : C - ((cost eps keeps g : ℚ) : ℝ) < eps)
    (joint : Rec → Bool) (i j : D) (hij : i ≠ j) :
    (∀ d, ¬ Draws recOf keeps g d) ∧
      (∀ d, C < (eps : ℝ) * (insert (recOf d) (keeps g)).card) ∧
      ¬ FaithfulNonnegDiagonal (tableForm (partyScore (fun a => if a ∈ keeps g then (eps : ℝ) else 0)
        (keepsB (fun d a => decide (d ∈ of a)) joint))) (LinearEquiv.refl ℝ (D → ℝ)) ∧
      ∀ σ : Equiv.Perm D, ∀ k l : D,
        partyScore (fun a => if a ∈ keeps g then (eps : ℝ) else 0)
            (keepsB (fun d a => decide (d ∈ of a)) joint) (σ k) (σ l) =
          partyScore (fun a => if a ∈ keeps g then (eps : ℝ) else 0)
            (keepsB (fun d a => decide (d ∈ of a)) joint) k l := by
  have htwo : 2 ≤ (Finset.univ : Finset D).card := by
    have hsub : ({i, j} : Finset D) ⊆ Finset.univ := Finset.subset_univ _
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hij] at this
    exact this
  have hjoint : ∀ r ∈ keeps g, 2 ≤ (of r).card := by
    intro r hr
    rw [hhom r hr]
    exact htwo
  have hnone := where_every_kept_record_is_joint_nothing_is_drawn_alone recOf of hfam keeps g hjoint
  refine ⟨hnone, fun d => ?_, a_homogenized_step_tells_no_member_apart eps keeps g of hhom joint i j hij,
    fun σ k l => a_homogenized_table_is_symmetric eps keeps g of hhom joint σ k l⟩
  have hd : recOf d ∉ keeps g := hnone d
  have h := at_saturation_no_new_record_fits eps C keeps g hsat {recOf d}
    (by rw [Finset.singleton_subset_iff]; exact hd) heps
  rwa [Finset.union_comm, ← Finset.insert_eq] at h

/-- 5. **The horizon count.** With C the area A over l_P^2 times one quantum, and each record priced at four
quanta, C over the price is A over four l_P^2. -/
theorem the_horizon_count (epsP : ℚ) (hP : 0 < epsP) (A l2 : ℝ) (hl : 0 < l2) :
    A / l2 * (epsP : ℝ) / ((4 * epsP : ℚ) : ℝ) = A / (4 * l2) := by
  have hPR : (0 : ℝ) < epsP := by exact_mod_cast hP
  push_cast
  field_simp

/-- 6. **The horizon ceiling.** The number of kept records is at most the floor of A over four l_P^2. -/
theorem the_horizon_ceiling {Rec G : Type*} (epsP : ℚ) (hP : 0 < epsP) (A l2 : ℝ) (hl : 0 < l2)
    (keeps : G → Finset Rec) (g : G) (hC : ((cost (4 * epsP) keeps g : ℚ) : ℝ) ≤ A / l2 * epsP) :
    (keeps g).card ≤ ⌊A / (4 * l2)⌋₊ := by
  have h4 : PaysEpsilon (4 * epsP) := by unfold PaysEpsilon; linarith
  have := the_record_count_is_at_most_the_floor (4 * epsP) h4 (A / l2 * epsP) keeps g hC
  rwa [the_horizon_count epsP hP A l2 hl] at this

/-- 7. **The horizon saturates exactly at that count.** -/
theorem the_horizon_saturates_at_the_area_count {Rec G : Type*} (epsP : ℚ) (hP : 0 < epsP) (A l2 : ℝ)
    (hl : 0 < l2) (keeps : G → Finset Rec) (g : G)
    (hC : ((cost (4 * epsP) keeps g : ℚ) : ℝ) ≤ A / l2 * epsP) :
    A / l2 * epsP - ((cost (4 * epsP) keeps g : ℚ) : ℝ) < ((4 * epsP : ℚ) : ℝ) ↔
      (keeps g).card = ⌊A / (4 * l2)⌋₊ := by
  have h4 : PaysEpsilon (4 * epsP) := by unfold PaysEpsilon; linarith
  have := saturated_iff_the_count_is_the_floor (4 * epsP) h4 (A / l2 * epsP) keeps g hC
  rwa [the_horizon_count epsP hP A l2 hl] at this

/-- 8. **Below one record.** With C under the price, a step whose bill is at most C keeps nothing. -/
theorem below_one_record_nothing_is_kept {Rec G : Type*} (eps : ℚ) (heps : PaysEpsilon eps) (C : ℝ)
    (hC1 : C < eps) (keeps : G → Finset Rec) (g : G) (hC : ((cost eps keeps g : ℚ) : ℝ) ≤ C) :
    keeps g = ∅ := by
  have hpos : (0 : ℝ) < eps := by exact_mod_cast heps
  have h := the_record_count_is_at_most_the_floor eps heps C keeps g hC
  have h0 : ⌊C / (eps : ℝ)⌋₊ = 0 := by
    rw [Nat.floor_eq_zero, div_lt_one hpos]
    exact hC1
  rw [h0, Nat.le_zero, Finset.card_eq_zero] at h
  exact h

/-- 8. With the area reading, a horizon smaller than four l_P^2 keeps no record. -/
theorem a_horizon_under_four_Planck_areas_keeps_no_record {Rec G : Type*} (epsP : ℚ) (hP : 0 < epsP)
    (A l2 : ℝ) (hl : 0 < l2) (hA : A < 4 * l2) (keeps : G → Finset Rec) (g : G)
    (hC : ((cost (4 * epsP) keeps g : ℚ) : ℝ) ≤ A / l2 * epsP) :
    keeps g = ∅ := by
  have h := the_horizon_ceiling epsP hP A l2 hl keeps g hC
  have h0 : ⌊A / (4 * l2)⌋₊ = 0 := by
    rw [Nat.floor_eq_zero, div_lt_one (by linarith)]
    exact hA
  rw [h0, Nat.le_zero, Finset.card_eq_zero] at h
  exact h

/-- 9. **Row 330's control as a horizon of area four l_P^2.** The count is one; its ceiling step, the tie's record
alone, fits the count, and the tie's family is carried to itself by every permutation of the two members. -/
theorem row_330s_control_as_a_horizon_of_four_Planck_areas (l2 : ℝ) (hl : 0 < l2) :
    ⌊(4 * l2) / (4 * l2)⌋₊ = 1 ∧ (Control.keeps 2).card = ⌊(4 * l2) / (4 * l2)⌋₊ ∧
      ∀ σ : Equiv.Perm (Fin 2), (Control.of 2).map σ.toEmbedding = Control.of 2 := by
  have h1 : ⌊(4 * l2) / (4 * l2)⌋₊ = 1 := by
    rw [div_self (by linarith), Nat.floor_one]
  have h2 : Control.keeps 2 = {2} := by decide
  have hof : Control.of 2 = Finset.univ := by decide
  refine ⟨h1, ?_, fun σ => ?_⟩
  · rw [h1, h2, Finset.card_singleton]
  · rw [hof]
    exact Finset.map_univ_equiv σ

end APFBuilder.HorizonEnd
