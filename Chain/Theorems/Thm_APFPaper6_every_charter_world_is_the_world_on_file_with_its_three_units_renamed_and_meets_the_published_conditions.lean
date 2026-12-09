/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-21; not gated, not reviewed)
name: APFPaper6_every_charter_world_is_the_world_on_file_with_its_three_units_renamed_and_meets_the_published_conditions
title: In a charter world the three units are three square turns; renaming the units of the world on file to them keeps sums, products and reverses and loses no number; the step of a charter world is the step on file renamed; so every charter world meets the published conditions as this seat has written them
inputs_revision: 2026-11-20.2 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-21 11:17 HST, "yes - lets keep pushing here and get as far as we can in
 one go..." (a direction; no ruling). His ruling of 2026-11-21 08:14 HST that at a corner the quarter
 turn is about the third axis (this seat's record), as it stands in the charter of pass 162.
 Def_APFPaper6_TheThreeUnitsRenamed (this pass); Def_APFPaper6_TheCharterOfTheStep and the theorem files
 of passes 159, 161 and 162.
consumes_inputs: none.
standing: PROVED, with parts in any commutative ring, from the four lines of the charter of pass 162. Three
 of those lines are supplied and one is ruled; the charter says which. Nothing here is derived from
 the declared inputs. The published conditions are the three this seat has written (the published eq.
 17, eq. 19 and the half turns); their match with the page is by reading.
statement:
 (minus_one_among_numbers_with_parts_in_a_ring).
 (square_sides_with_the_third_the_product_have_the_whole_table) from the two squares and the five
 relations of pass 156: all nine products of the three units.
 (in_a_charter_world_the_three_units_are_three_square_turns).
 (three_square_turns_have_no_first_part) where what gives nothing when doubled is nothing.
 (renaming_the_units_to_three_square_turns_keeps_products) the product of two renamed numbers is the
 renamed product.
 (renaming_the_units_keeps_sums_and_plain_numbers_and_sends_the_units_on_file_to_the_new_ones).
 (renaming_the_units_to_three_square_turns_and_reading_back_gives_the_number) no number is lost.
 (renaming_the_units_of_a_piece_keeps_products_sums_reverses_and_plain_numbers).
 (renaming_the_units_of_a_half_piece_gives_the_half_piece_of_the_new_unit).
 (renaming_the_units_goes_through_a_sum_over_a_list),
 (the_overlaps_of_a_renamed_step_are_the_renamed_overlaps).
 (a_step_with_its_units_renamed_meets_the_published_conditions_the_step_meets) for any step on the
 eight corners: can be undone, adds to a plain number, kept by the half turns.
 (the_step_of_a_charter_world_is_the_step_on_file_with_its_units_renamed).
 (every_charter_world_meets_the_published_conditions) THE THEOREM: Charter W gives
 MeetsThePublishedConditions W.
not_claimed: that the renaming reaches every number (only that it loses none); the charter's own lines;
 that the published conditions are all of the published work's conditions; their theorem that nothing
 else meets them; anything from the inputs.
-/
import Definitions.Def_APFPaper6_TheThreeUnitsRenamed
import Theorems.Thm_APFPaper6_a_charter_world_has_square_sides_the_world_on_file_meets_the_charter_and_the_published_conditions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.TypeStar

namespace APFPaper6.TurnRuleK

variable {K : Type*} [CommRing K]

theorem minus_one_among_numbers_with_parts_in_a_ring : (-1 : NumK K) = ⟨-1, 0, 0, 0⟩ := by
  show (⟨-1, -0, -0, -0⟩ : NumK K) = ⟨-1, 0, 0, 0⟩
  ext <;> simp only [neg_zero]

theorem square_sides_with_the_third_the_product_have_the_whole_table
    (a b c : NumK K) (ha : a * a = -1) (hc : c * c = -1) (h1 : c * a = -(a * c))
    (h2 : b = c * a) (h3 : c = a * b) (h4 : a * b = -(b * a)) (h5 : b * c = -(c * b)) :
    ThreeSquareTurns a b c := by
  have hab : a * b = c := h3.symm
  have hba : b * a = -c := by
    have e : b * a = -(a * b) := by rw [h4, neg_neg]
    rw [e, hab]
  have hca : c * a = b := h2.symm
  have hac : a * c = -b := by
    have e : a * c = -(c * a) := by rw [h1, neg_neg]
    rw [e, hca]
  have hbb : b * b = -1 := by
    calc b * b = c * a * b := by rw [hca]
      _ = c * (a * b) := mul_assoc _ _ _
      _ = c * c := by rw [hab]
      _ = -1 := hc
  have hcb : c * b = -a := by
    calc c * b = c * (c * a) := by rw [hca]
      _ = c * c * a := (mul_assoc _ _ _).symm
      _ = -1 * a := by rw [hc]
      _ = -a := neg_one_mul a
  have hbc : b * c = a := by rw [h5, hcb, neg_neg]
  have m1 := minus_one_among_numbers_with_parts_in_a_ring (K := K)
  refine ⟨?_, ?_, ?_, hab, hba, hbc, hcb, hca, hac⟩
  · show a * a = ⟨-1, 0, 0, 0⟩
    rw [ha, m1]
  · show b * b = ⟨-1, 0, 0, 0⟩
    rw [hbb, m1]
  · show c * c = ⟨-1, 0, 0, 0⟩
    rw [hc, m1]

theorem in_a_charter_world_the_three_units_are_three_square_turns
    (W : StepWorld K) (h : Charter W) : ThreeSquareTurns W.first W.second W.third := by
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    in_a_charter_world_the_sides_are_square_and_the_third_is_the_product W h
  exact square_sides_with_the_third_the_product_have_the_whole_table W.first W.second W.third
    h.supplied_the_units_are_turns.1 h.supplied_the_units_are_turns.2 h1 h2 h3 h4 h5

theorem three_square_turns_have_no_first_part (hK : ∀ t : K, t + t = 0 → t = 0)
    (a b c : NumK K) (h : ThreeSquareTurns a b c) : a.r = 0 ∧ b.r = 0 ∧ c.r = 0 := by
  obtain ⟨_, _, _, hab, hba, hbc, hcb, hca, hac⟩ := h
  have e1 := congrArg NumK.r hab
  have e2 := congrArg NumK.r hba
  have e3 := congrArg NumK.r hbc
  have e4 := congrArg NumK.r hcb
  have e5 := congrArg NumK.r hca
  have e6 := congrArg NumK.r hac
  simp only [qmulK, negK] at e1 e2 e3 e4 e5 e6
  refine ⟨hK _ ?_, hK _ ?_, hK _ ?_⟩
  · linear_combination (-1 : K) * e3 + e4
  · linear_combination (-1 : K) * e5 + e6
  · linear_combination (-1 : K) * e1 + e2

theorem renaming_the_units_to_three_square_turns_keeps_products
    (a b c : NumK K) (h : ThreeSquareTurns a b c) (p q : NumK K) :
    qmulK (renamed a b c p) (renamed a b c q) = renamed a b c (qmulK p q) := by
  obtain ⟨haa, hbb, hcc, hab, hba, hbc, hcb, hca, hac⟩ := h
  have haa_r := congrArg NumK.r haa
  have haa_x := congrArg NumK.x haa
  have haa_y := congrArg NumK.y haa
  have haa_z := congrArg NumK.z haa
  have hbb_r := congrArg NumK.r hbb
  have hbb_x := congrArg NumK.x hbb
  have hbb_y := congrArg NumK.y hbb
  have hbb_z := congrArg NumK.z hbb
  have hcc_r := congrArg NumK.r hcc
  have hcc_x := congrArg NumK.x hcc
  have hcc_y := congrArg NumK.y hcc
  have hcc_z := congrArg NumK.z hcc
  have hab_r := congrArg NumK.r hab
  have hab_x := congrArg NumK.x hab
  have hab_y := congrArg NumK.y hab
  have hab_z := congrArg NumK.z hab
  have hba_r := congrArg NumK.r hba
  have hba_x := congrArg NumK.x hba
  have hba_y := congrArg NumK.y hba
  have hba_z := congrArg NumK.z hba
  have hbc_r := congrArg NumK.r hbc
  have hbc_x := congrArg NumK.x hbc
  have hbc_y := congrArg NumK.y hbc
  have hbc_z := congrArg NumK.z hbc
  have hcb_r := congrArg NumK.r hcb
  have hcb_x := congrArg NumK.x hcb
  have hcb_y := congrArg NumK.y hcb
  have hcb_z := congrArg NumK.z hcb
  have hca_r := congrArg NumK.r hca
  have hca_x := congrArg NumK.x hca
  have hca_y := congrArg NumK.y hca
  have hca_z := congrArg NumK.z hca
  have hac_r := congrArg NumK.r hac
  have hac_x := congrArg NumK.x hac
  have hac_y := congrArg NumK.y hac
  have hac_z := congrArg NumK.z hac
  simp only [qmulK, negK] at haa_r haa_x haa_y haa_z hbb_r hbb_x hbb_y hbb_z hcc_r hcc_x hcc_y hcc_z hab_r hab_x hab_y hab_z hba_r hba_x hba_y hba_z hbc_r hbc_x hbc_y hbc_z hcb_r hcb_x hcb_y hcb_z hca_r hca_x hca_y hca_z hac_r hac_x hac_y hac_z
  ext
  · simp only [renamed, qmulK]
    linear_combination p.x * q.x * haa_r + p.x * q.y * hab_r + p.x * q.z * hac_r + p.y * q.x * hba_r + p.y * q.y * hbb_r + p.y * q.z * hbc_r + p.z * q.x * hca_r + p.z * q.y * hcb_r + p.z * q.z * hcc_r
  · simp only [renamed, qmulK]
    linear_combination p.x * q.x * haa_x + p.x * q.y * hab_x + p.x * q.z * hac_x + p.y * q.x * hba_x + p.y * q.y * hbb_x + p.y * q.z * hbc_x + p.z * q.x * hca_x + p.z * q.y * hcb_x + p.z * q.z * hcc_x
  · simp only [renamed, qmulK]
    linear_combination p.x * q.x * haa_y + p.x * q.y * hab_y + p.x * q.z * hac_y + p.y * q.x * hba_y + p.y * q.y * hbb_y + p.y * q.z * hbc_y + p.z * q.x * hca_y + p.z * q.y * hcb_y + p.z * q.z * hcc_y
  · simp only [renamed, qmulK]
    linear_combination p.x * q.x * haa_z + p.x * q.y * hab_z + p.x * q.z * hac_z + p.y * q.x * hba_z + p.y * q.y * hbb_z + p.y * q.z * hbc_z + p.z * q.x * hca_z + p.z * q.y * hcb_z + p.z * q.z * hcc_z

theorem renaming_the_units_keeps_sums_and_plain_numbers_and_sends_the_units_on_file_to_the_new_ones
    (a b c p q : NumK K) (t : K) :
    renamed a b c (plusK p q) = plusK (renamed a b c p) (renamed a b c q)
      ∧ renamed a b c (minusK p q) = minusK (renamed a b c p) (renamed a b c q)
      ∧ renamed a b c ⟨t, 0, 0, 0⟩ = ⟨t, 0, 0, 0⟩
      ∧ renamed a b c (unitK 0) = a ∧ renamed a b c (unitK 1) = b
      ∧ renamed a b c (unitK 2) = c := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext <;> simp only [renamed, plusK, minusK, unitK] <;> ring)

theorem renaming_the_units_to_three_square_turns_and_reading_back_gives_the_number
    (hK : ∀ t : K, t + t = 0 → t = 0) (a b c : NumK K) (h : ThreeSquareTurns a b c)
    (q : NumK K) : renamedBack a b c (renamed a b c q) = q := by
  obtain ⟨ha0, hb0, hc0⟩ := three_square_turns_have_no_first_part hK a b c h
  obtain ⟨haa, hbb, hcc, hab, hba, hbc, hcb, hca, hac⟩ := h
  have haa_r := congrArg NumK.r haa
  have hbb_r := congrArg NumK.r hbb
  have hcc_r := congrArg NumK.r hcc
  have hab_r := congrArg NumK.r hab
  have hba_r := congrArg NumK.r hba
  have hbc_r := congrArg NumK.r hbc
  have hcb_r := congrArg NumK.r hcb
  have hca_r := congrArg NumK.r hca
  have hac_r := congrArg NumK.r hac
  simp only [qmulK, negK] at haa_r hbb_r hcc_r hab_r hba_r hbc_r hcb_r hca_r hac_r
  have na : a.x * a.x + a.y * a.y + a.z * a.z = 1 := by
    linear_combination (-1 : K) * haa_r + a.r * ha0
  have nb : b.x * b.x + b.y * b.y + b.z * b.z = 1 := by
    linear_combination (-1 : K) * hbb_r + b.r * hb0
  have nc : c.x * c.x + c.y * c.y + c.z * c.z = 1 := by
    linear_combination (-1 : K) * hcc_r + c.r * hc0
  have dab : a.x * b.x + a.y * b.y + a.z * b.z = 0 := by
    linear_combination (-1 : K) * hab_r + b.r * ha0 - hc0
  have dba : b.x * a.x + b.y * a.y + b.z * a.z = 0 := by
    linear_combination (-1 : K) * hba_r + a.r * hb0 + hc0
  have dbc : b.x * c.x + b.y * c.y + b.z * c.z = 0 := by
    linear_combination (-1 : K) * hbc_r + c.r * hb0 - ha0
  have dcb : c.x * b.x + c.y * b.y + c.z * b.z = 0 := by
    linear_combination (-1 : K) * hcb_r + b.r * hc0 + ha0
  have dca : c.x * a.x + c.y * a.y + c.z * a.z = 0 := by
    linear_combination (-1 : K) * hca_r + a.r * hc0 - hb0
  have dac : a.x * c.x + a.y * c.y + a.z * c.z = 0 := by
    linear_combination (-1 : K) * hac_r + c.r * ha0 + hb0
  ext
  · simp only [renamedBack, renamed]
    linear_combination q.x * ha0 + q.y * hb0 + q.z * hc0
  · simp only [renamedBack, renamed]
    linear_combination q.x * na + q.y * dba + q.z * dca
  · simp only [renamedBack, renamed]
    linear_combination q.x * dab + q.y * nb + q.z * dcb
  · simp only [renamedBack, renamed]
    linear_combination q.x * dac + q.y * dbc + q.z * nc

theorem renaming_the_units_of_a_piece_keeps_products_sums_reverses_and_plain_numbers
    (hK : ∀ t : K, t + t = 0 → t = 0) (a b c : NumK K) (h : ThreeSquareTurns a b c)
    (P P' : PieceK K) (t : K) :
    renamedPiece a b c (pmul P P') = pmul (renamedPiece a b c P) (renamedPiece a b c P')
      ∧ renamedPiece a b c (padd P P') = padd (renamedPiece a b c P) (renamedPiece a b c P')
      ∧ renamedPiece a b c (padj P) = padj (renamedPiece a b c P)
      ∧ renamedPiece a b c (pscal t) = pscal t
      ∧ renamedPiece a b c pzero = pzero := by
  obtain ⟨ha0, hb0, hc0⟩ := three_square_turns_have_no_first_part hK a b c h
  have hm := renaming_the_units_to_three_square_turns_keeps_products a b c h
  have hp := fun p q : NumK K =>
    (renaming_the_units_keeps_sums_and_plain_numbers_and_sends_the_units_on_file_to_the_new_ones
      a b c p q 0).1
  have hmi := fun p q : NumK K =>
    (renaming_the_units_keeps_sums_and_plain_numbers_and_sends_the_units_on_file_to_the_new_ones
      a b c p q 0).2.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show (⟨renamed a b c (minusK (qmulK P.near P'.near) (qmulK P.far P'.far)),
          renamed a b c (plusK (qmulK P.near P'.far) (qmulK P.far P'.near))⟩ : PieceK K)
        = ⟨minusK (qmulK (renamed a b c P.near) (renamed a b c P'.near))
              (qmulK (renamed a b c P.far) (renamed a b c P'.far)),
            plusK (qmulK (renamed a b c P.near) (renamed a b c P'.far))
              (qmulK (renamed a b c P.far) (renamed a b c P'.near))⟩
    rw [hmi, hp, hm, hm, hm, hm]
  · ext <;> simp only [renamedPiece, renamed, padd, plusK] <;> ring
  · ext <;> simp only [renamedPiece, renamed, padj, conjK, negK, ha0, hb0, hc0] <;> ring
  · ext <;> simp only [renamedPiece, renamed, pscal] <;> ring
  · ext <;> simp only [renamedPiece, renamed, pzero] <;> ring

theorem renaming_the_units_of_a_half_piece_gives_the_half_piece_of_the_new_unit
    (a b c : NumK K) (s : Bool) :
    renamedPiece a b c (halfPiece 0 s) = halfOf a s
      ∧ renamedPiece a b c (halfPiece 1 s) = halfOf b s
      ∧ renamedPiece a b c (halfPiece 2 s) = halfOf c s := by
  cases s <;>
    (refine ⟨?_, ?_, ?_⟩ <;>
      (ext <;> simp only [renamedPiece, renamed, halfPiece, halfOf, unitK, negK] <;> ring))

theorem renaming_the_units_goes_through_a_sum_over_a_list {α : Type} (a b c : NumK K)
    (l : List α) (f : α → PieceK K) :
    sumOver l (fun x => renamedPiece a b c (f x)) = renamedPiece a b c (sumOver l f) := by
  induction l with
  | nil =>
    show pzero = renamedPiece a b c pzero
    ext <;> simp only [renamedPiece, renamed, pzero] <;> ring
  | cons x l ih =>
    show padd (renamedPiece a b c (f x)) (sumOver l (fun x => renamedPiece a b c (f x)))
      = renamedPiece a b c (padd (f x) (sumOver l f))
    rw [ih]
    ext <;> simp only [renamedPiece, renamed, padd, plusK] <;> ring

theorem the_overlaps_of_a_renamed_step_are_the_renamed_overlaps
    (hK : ∀ t : K, t + t = 0 → t = 0) (a b c : NumK K) (h : ThreeSquareTurns a b c)
    (A : Bool → Bool → Bool → PieceK K) (g1 g2 g3 : Gap) :
    overlapOne (fun s1 s2 s3 => renamedPiece a b c (A s1 s2 s3)) g1 g2 g3
        = renamedPiece a b c (overlapOne A g1 g2 g3)
      ∧ overlapOther (fun s1 s2 s3 => renamedPiece a b c (A s1 s2 s3)) g1 g2 g3
        = renamedPiece a b c (overlapOther A g1 g2 g3) := by
  have hm : ∀ X Y : PieceK K,
      pmul (renamedPiece a b c X) (renamedPiece a b c Y) = renamedPiece a b c (pmul X Y) :=
    fun X Y =>
      (renaming_the_units_of_a_piece_keeps_products_sums_reverses_and_plain_numbers hK a b c h
        X Y 0).1.symm
  have hr : ∀ X : PieceK K, padj (renamedPiece a b c X) = renamedPiece a b c (padj X) :=
    fun X =>
      (renaming_the_units_of_a_piece_keeps_products_sums_reverses_and_plain_numbers hK a b c h
        X X 0).2.2.1.symm
  constructor <;>
    simp only [overlapOne, overlapOther, hr, hm, renaming_the_units_goes_through_a_sum_over_a_list]

theorem a_step_with_its_units_renamed_meets_the_published_conditions_the_step_meets
    (hK : ∀ t : K, t + t = 0 → t = 0) (a b c : NumK K) (h : ThreeSquareTurns a b c)
    (A : Bool → Bool → Bool → PieceK K) (n m : K) :
    (CanBeUndone A n → CanBeUndone (fun s1 s2 s3 => renamedPiece a b c (A s1 s2 s3)) n)
      ∧ (AddsTo A m → AddsTo (fun s1 s2 s3 => renamedPiece a b c (A s1 s2 s3)) m)
      ∧ (KeptByHalfTurns A
          → KeptByHalfTurns (fun s1 s2 s3 => renamedPiece a b c (A s1 s2 s3))) := by
  have ov := the_overlaps_of_a_renamed_step_are_the_renamed_overlaps hK a b c h A
  have hs : ∀ t : K, renamedPiece a b c (pscal t) = pscal t := fun t =>
    (renaming_the_units_of_a_piece_keeps_products_sums_reverses_and_plain_numbers hK a b c h
      pzero pzero t).2.2.2.1
  have hz : renamedPiece a b c (pzero : PieceK K) = pzero :=
    (renaming_the_units_of_a_piece_keeps_products_sums_reverses_and_plain_numbers hK a b c h
      pzero pzero 0).2.2.2.2
  have hm : ∀ X Y : PieceK K,
      pmul (renamedPiece a b c X) (renamedPiece a b c Y) = renamedPiece a b c (pmul X Y) :=
    fun X Y =>
      (renaming_the_units_of_a_piece_keeps_products_sums_reverses_and_plain_numbers hK a b c h
        X Y 0).1.symm
  refine ⟨fun hu => ?_, fun ha => ?_, fun hk => ?_⟩
  · obtain ⟨u1, u2, u3⟩ := hu
    refine ⟨?_, ?_, fun g1 g2 g3 hg => ⟨?_, ?_⟩⟩
    · rw [(ov Gap.same Gap.same Gap.same).1, u1, hs]
    · rw [(ov Gap.same Gap.same Gap.same).2, u2, hs]
    · rw [(ov g1 g2 g3).1, (u3 g1 g2 g3 hg).1, hz]
    · rw [(ov g1 g2 g3).2, (u3 g1 g2 g3 hg).2, hz]
  · have ha' : (sumOver [true, false] fun s1 => sumOver [true, false] fun s2 =>
        sumOver [true, false] fun s3 => A s1 s2 s3) = pscal m := ha
    show (sumOver [true, false] fun s1 => sumOver [true, false] fun s2 =>
        sumOver [true, false] fun s3 => renamedPiece a b c (A s1 s2 s3)) = pscal m
    simp only [renaming_the_units_goes_through_a_sum_over_a_list]
    rw [ha', hs]
  · obtain ⟨ux, vx, uy, vy, uz, vz, e1, e2, e3, f1, f2, f3⟩ := hk
    refine ⟨renamedPiece a b c ux, renamedPiece a b c vx, renamedPiece a b c uy,
      renamedPiece a b c vy, renamedPiece a b c uz, renamedPiece a b c vz, ?_, ?_, ?_,
      fun s1 s2 s3 => ?_, fun s1 s2 s3 => ?_, fun s1 s2 s3 => ?_⟩
    · rw [hm, e1, hs]
    · rw [hm, e2, hs]
    · rw [hm, e3, hs]
    · show pmul (renamedPiece a b c ux) (renamedPiece a b c (A s1 s2 s3))
        = pmul (renamedPiece a b c (A s1 (!s2) (!s3))) (renamedPiece a b c ux)
      rw [hm, hm, f1]
    · show pmul (renamedPiece a b c uy) (renamedPiece a b c (A s1 s2 s3))
        = pmul (renamedPiece a b c (A (!s1) s2 (!s3))) (renamedPiece a b c uy)
      rw [hm, hm, f2]
    · show pmul (renamedPiece a b c uz) (renamedPiece a b c (A s1 s2 s3))
        = pmul (renamedPiece a b c (A (!s1) (!s2) s3)) (renamedPiece a b c uz)
      rw [hm, hm, f3]

theorem the_step_of_a_charter_world_is_the_step_on_file_with_its_units_renamed
    (W : StepWorld K) (h : Charter W) (s1 s2 s3 : Bool) :
    W.step s1 s2 s3 = renamedPiece W.first W.second W.third (ourPiece s1 s2 s3) := by
  have ht := in_a_charter_world_the_three_units_are_three_square_turns W h
  have hK := h.supplied_what_gives_nothing_when_doubled_is_nothing
  have hm := fun X Y : PieceK K =>
    (renaming_the_units_of_a_piece_keeps_products_sums_reverses_and_plain_numbers hK
      W.first W.second W.third ht X Y 0).1
  rw [h.supplied_the_step_is_three_records_one_along_each_axis]
  show pmul (halfOf W.third s3) (pmul (halfOf W.second s2) (halfOf W.first s1))
    = renamedPiece W.first W.second W.third
        (pmul (halfPiece 2 s3) (pmul (halfPiece 1 s2) (halfPiece 0 s1)))
  rw [hm, hm,
    (renaming_the_units_of_a_half_piece_gives_the_half_piece_of_the_new_unit
      W.first W.second W.third s1).1,
    (renaming_the_units_of_a_half_piece_gives_the_half_piece_of_the_new_unit
      W.first W.second W.third s2).2.1,
    (renaming_the_units_of_a_half_piece_gives_the_half_piece_of_the_new_unit
      W.first W.second W.third s3).2.2]

theorem every_charter_world_meets_the_published_conditions (W : StepWorld K) (h : Charter W) :
    MeetsThePublishedConditions W := by
  have hK := h.supplied_what_gives_nothing_when_doubled_is_nothing
  have ht := in_a_charter_world_the_three_units_are_three_square_turns W h
  have hstep : W.step
      = fun s1 s2 s3 => renamedPiece W.first W.second W.third (ourPiece s1 s2 s3) := by
    funext s1 s2 s3
    exact the_step_of_a_charter_world_is_the_step_on_file_with_its_units_renamed W h s1 s2 s3
  obtain ⟨t1, t2, t3⟩ :=
    a_step_with_its_units_renamed_meets_the_published_conditions_the_step_meets hK
      W.first W.second W.third ht ourPiece 64 8
  refine ⟨?_, ?_, ?_⟩
  · rw [hstep]
    exact t1 our_step_can_be_undone
  · rw [hstep]
    exact t2 the_pieces_of_our_step_add_to_eight
  · rw [hstep]
    exact t3 the_half_turns_keep_our_step

end APFPaper6.TurnRuleK
