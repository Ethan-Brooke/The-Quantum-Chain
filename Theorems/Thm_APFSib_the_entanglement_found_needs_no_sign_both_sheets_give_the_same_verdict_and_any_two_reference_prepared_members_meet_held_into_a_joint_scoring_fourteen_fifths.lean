/-
APF Foundation Ledger — private research, Sib
name: APFSib_the_entanglement_found_needs_no_sign_both_sheets_give_the_same_verdict_and_any_two_reference_prepared_members_meet_held_into_a_joint_scoring_fourteen_fifths
title: The entanglement found needs no sign: both sheets give the same verdict, and any two reference-prepared members meet held into a joint scoring fourteen fifths
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author's word (11:24). Auditor 228. Seekers 312 to 314 (the reference-prepared receiver: both rings at
 the same sign pair, its state (z, z)/2). The sums-of-pairs packet (Closet 50240d3) and the held-meeting packet
 (Closet c62f8ea).
status: theorems on supplied definitions, on `qturn2` and on the two earlier packets.
statement:
 1. An other-sheet pair is a pair with the second member conjugated, and a conjugated unit member is a unit member.
 2. So every mixture of other-sheet pairs scores at most two on Z, X, B0, B1.
 3. The two-lit joint is a sum of two other-sheet pairs and is no other-sheet pair. So on the other sheet too it
    reads as no mixture of pairs.
 4. A joint turned by a number of size one reads alike, and its score on the turned settings is unchanged.
 5. The held meeting of two members that are flat up to numbers a and b of size one is the met joint turned by ab;
    so any two such members meet held into a joint scoring fourteen fifths.
 6. On the other sheet, the held meeting of two flat members is the met joint turned by minus i, and scores
    fourteen fifths too.
note: Auditor 228 found that on the receiver's actual heading pairs, whose numbers are all one of the four units
 times 1 + i, exchange up to a quarter turn passes for the ordinary and the exchanged store alike. So exchange cannot
 settle P10's sign there. This packet shows the entanglement found does not depend on that sign: a joint's being no
 mixture of pairs, and its score, are the same on either sheet. What the sign decides is how a turn of one member
 acts on the joint, not which joints are entangled. A flat member is Seekers 312 to 314's reference-prepared receiver
 state (z, z)/2 at z = 1 + i, and at any other reference z is a unit times 1 + i, so the member is that unit times
 the flat one. No count change is claimed. No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_MixturesOfOtherSheetPairsAndTheirScoreOnTheFourRealSettings
import Theorems.Thm_APFSib_the_held_meeting_of_two_flat_members_is_a_hold_that_leaves_a_joint_no_mixture_of_pairs_reads_as_the_two_lit_joint_turned_on_one_member_scoring_fourteen_fifths

set_option autoImplicit false

namespace APFSib.BothSheets

open Matrix Complex APFSib.SumsOfPairs APFSib.HeldMeeting APFSib.HoldWorld
open scoped Kronecker

/-- 1. An other-sheet pair is a pair with the second member conjugated. -/
theorem an_other_sheet_pair_is_a_pair_with_the_second_member_conjugated (x y : Fin 2 → ℂ) :
    pairC x y = pair x (fun j => star (y j)) := rfl

/-- 1. A conjugated unit member is a unit member. -/
theorem a_conjugated_member_reads_the_unit_alike (y : Fin 2 → ℂ) :
    APFSib.K2Readout.state (fun j => star (y j)) 1 = APFSib.K2Readout.state y 1 := by
  rw [a_member_reads_the_unit_as_its_sum_of_squares, a_member_reads_the_unit_as_its_sum_of_squares]
  simp

/-- 2. Every mixture of other-sheet pairs scores at most two. -/
theorem every_mixture_of_other_sheet_pairs_scores_at_most_two {k : ℕ} (w : Fin k → ℝ)
    (xs ys : Fin k → Fin 2 → ℂ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hx : ∀ i, APFSib.K2Readout.state (xs i) 1 = 1) (hy : ∀ i, APFSib.K2Readout.state (ys i) 1 = 1) :
    mixChshC w xs ys ≤ 2 := by
  have e : mixChshC w xs ys = mixChsh w xs (fun i j => star (ys i j)) := rfl
  rw [e]
  refine every_mixture_of_pairs_scores_at_most_two w xs _ hw hs hx fun i => ?_
  rw [a_conjugated_member_reads_the_unit_alike, hy i]

/-- 3. The two-lit joint is a sum of two other-sheet pairs. -/
theorem the_two_lit_joint_is_a_sum_of_two_other_sheet_pairs :
    bell = c • (pairC (Pi.single 0 1) (Pi.single 0 1) + pairC (Pi.single 1 1) (Pi.single 1 1)) := by
  funext p; rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [bell, pairC]

/-- 3. The two-lit joint is no other-sheet pair. -/
theorem the_two_lit_joint_is_no_other_sheet_pair : ¬ ∃ x y : Fin 2 → ℂ, pairC x y = bell := by
  rintro ⟨x, y, h⟩
  exact the_two_lit_joint_is_no_pair ⟨x, fun j => star (y j), h⟩

/-- 3. So on the other sheet too the two-lit joint reads as no mixture of pairs. -/
theorem so_on_the_other_sheet_too_the_two_lit_joint_reads_as_no_mixture_of_pairs {k : ℕ} (w : Fin k → ℝ)
    (xs ys : Fin k → Fin 2 → ℂ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hx : ∀ i, APFSib.K2Readout.state (xs i) 1 = 1) (hy : ∀ i, APFSib.K2Readout.state (ys i) 1 = 1) :
    mixChshC w xs ys < chsh bell := by
  rw [the_two_lit_joint_scores_fourteen_fifths]
  have := every_mixture_of_other_sheet_pairs_scores_at_most_two w xs ys hw hs hx hy
  linarith

/-- 4. A joint turned by a number of size one reads alike. -/
theorem a_joint_turned_by_a_number_of_size_one_reads_alike (k : ℂ) (hk : star k * k = 1) (v : J → ℂ)
    (M : Matrix J J ℂ) : jread (k • v) M = jread v M := by
  simp only [jread, Matrix.mulVec_smul, star_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [← mul_assoc, mul_comm k (star k), hk, one_mul]

/-- 4. Its score on the turned settings is unchanged. -/
theorem the_score_on_the_turned_settings_is_blind_to_a_number_of_size_one (k : ℂ) (hk : star k * k = 1)
    (v : J → ℂ) : chshMet (k • v) = chshMet v := by
  simp only [chshMet, a_joint_turned_by_a_number_of_size_one_reads_alike k hk]

/-- 5. The held meeting of two members flat up to a and b is the met joint turned by ab. -/
theorem the_held_meeting_of_two_members_flat_up_to_numbers_is_the_met_joint_turned (a b : ℂ) :
    qturn2 *ᵥ pair (a • flat) (b • flat) = (a * b) • met := by
  have e : pair (a • flat) (b • flat) = (a * b) • pair flat flat := by
    funext p; simp [pair]; ring
  rw [e, Matrix.mulVec_smul, the_held_meeting_takes_two_flat_members_to_the_met_joint]

/-- 5. So any two members flat up to numbers of size one meet held into a joint scoring fourteen fifths. -/
theorem so_any_two_reference_prepared_members_meet_held_into_a_joint_scoring_fourteen_fifths (a b : ℂ)
    (ha : star a * a = 1) (hb : star b * b = 1) :
    chshMet (qturn2 *ᵥ pair (a • flat) (b • flat)) = 14 / 5 := by
  have hab : star (a * b) * (a * b) = 1 := by
    rw [star_mul', show star a * star b * (a * b) = (star a * a) * (star b * b) by ring, ha, hb, one_mul]
  rw [the_held_meeting_of_two_members_flat_up_to_numbers_is_the_met_joint_turned,
    the_score_on_the_turned_settings_is_blind_to_a_number_of_size_one _ hab, the_met_joint_scores_fourteen_fifths]

/-- 6. On the other sheet, the held meeting of two flat members is the met joint turned by minus i. -/
theorem on_the_other_sheet_the_held_meeting_of_two_flat_members_is_the_met_joint_turned :
    qturn2 *ᵥ pairC flat flat = (-I) • met := by
  have e : pairC flat flat = (-I) • pair flat flat := by
    funext p
    simp only [pairC, pair, flat, Pi.smul_apply, smul_eq_mul]
    apply Complex.ext <;> simp [c, Complex.mul_re, Complex.mul_im] <;> norm_num
  rw [e, Matrix.mulVec_smul, the_held_meeting_takes_two_flat_members_to_the_met_joint]

/-- 6. And scores fourteen fifths too. -/
theorem on_the_other_sheet_the_held_meeting_of_two_flat_members_scores_fourteen_fifths :
    chshMet (qturn2 *ᵥ pairC flat flat) = 14 / 5 := by
  have hk : star (-I) * (-I) = 1 := by simp
  rw [on_the_other_sheet_the_held_meeting_of_two_flat_members_is_the_met_joint_turned,
    the_score_on_the_turned_settings_is_blind_to_a_number_of_size_one _ hk, the_met_joint_scores_fourteen_fifths]

end APFSib.BothSheets
