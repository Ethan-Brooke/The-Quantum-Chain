/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-12; not gated, not reviewed, not proposed for landing)
name: APFSib_a_step_keeping_K1s_score_keeps_one_number_so_steps_keeping_it_with_records_reading_only_oriented_multiplicity_give_one_profile_for_one_oriented_multiplicity_with_no_call_7
title: A step that keeps K1's score keeps one number; so where every step keeps it and the records read only
 oriented multiplicity, one oriented multiplicity gives one continuation profile, and the family ends need no call 7
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-12 20:37 ("i is going to work"), a direction to take route (i) of Sib's review of
 20:31 (D-OM from record-free steps keeping overlaps, after Wigner and Peres), not a ruling. Sib 429 found that call 7
 at the ends carries exactly D-OM (one profile for one oriented multiplicity). Used: the master's numN, knockedN,
 tallyN, FamilyN, oppN (row 525), numN_parts, gext and the knock's number (row 528), tallyHerm (row 910), one
 number iff one oriented multiplicity (row 926), tallyHerm_renamed (row 932), omult and the oriented-multiplicity
 sentence as ReadsOnlyOrientedMultiplicity (row 517), and this packet's call 7 theorem 3.
status: PROVED (standard axioms). No definitions.
statement: in words. A tally's number is one Gaussian number for each ring; K1's score of two tallies is
 tallyHerm, the sum over rings of the first number's conjugate times the second.
 1. The size of the difference of two tallies' numbers is read from the score: the score of each with itself less
    the two cross scores.
 2. Numbers whose difference has size nought are one number.
 3. Tallies of one number have one score with every tally.
 4. A step on tallies that keeps the score of every two tallies sends tallies of one number to tallies of one
    number.
 5. So along any run of such steps one number stays one number.
 6. The knock keeps the score, so every run of knocks does (record 179's holds); renaming the rings keeps it.
 7. Where every step keeps the score and every record reads only oriented multiplicity (the sentence), tallies of
    one oriented multiplicity read alike after every run.
 8. With a family's profile taken as what the records read after each run of steps, the ends at one drawing and at
    one oriented multiplicity hold for families with no call 7 (by this packet's call 7 theorem 3).
 9. Control: on one ring, a step that turns one way's count over and not its reverse's sends the empty tally and a
    way beside its reverse (one number) to tallies of two numbers; so it does not keep the score.
note: What it shows. Call 7 at the family ends carries D-OM (Sib 429); here D-OM follows from one premise about
 steps, that every step a family's continuation takes keeps K1's score (7, 8), with the sentence for the records.
 The step from the score to one number is elementary (1-4): no linearity, no unitarity and no Wigner theorem is
 used, only that the score of a difference with itself is a sum of sizes. The premise is met by the holds as
 record 179 counts them (6); whether every step of a family that keeps no record of its members keeps the score
 (the converse of record 179's clause 3, or a reading of B06's "a process that keeps no record changes nothing that
 is recorded") is not shown and is the open step. The control (9) shows a step can be additive on raw tallies and
 still break one number. Not shown: the grid end on runs of hops; that "profile" as read here is B01's profile on
 the original occupant (rows 537 and 538 carry that reading there). No count change is claimed. No lane. No claim
 that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1
 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_K1OnRecordsOfTalliesTheComplexNumberOfATallyTheHermitianProductOfTwoTalliesNumbersAndATallyOfTwoWaysReadingTwiceAnOutputsUnit
import Theorems.Thm_APFOccupant_the_ends_at_a_place_and_at_the_field_hold_for_contexts_of_any_number_of_held_rings_so_no_end_needs_two
import Theorems.Thm_APFSib_the_gaussian_number_of_a_tally_is_its_oriented_multiplicity_with_the_knock_acting_knocking_twice_is_minus_one_and_every_such_reading_is_forced_through_it
import Theorems.Thm_APFSib_on_tallies_renaming_the_rings_is_unseen_by_the_score_the_reading_the_runs_S_the_tallies_and_K1s_score_Ns_second_ground_on_the_tallies_ends
import Theorems.Thm_APFSib_call_7_at_the_ends_is_one_profile_for_one_oriented_multiplicity_which_is_the_raw_forms_law_and_B01_with_the_oriented_multiplicity_sentence_does_not_give_it

set_option autoImplicit false

namespace APFSib.MobiusOccupant.ScoreKeepsNumbers

open APFOccupant.AnyRings APFSib.K1OnRecordsOfTallies APFOriented

variable {n : ℕ}

/-- 1. The size of the difference of two tallies' numbers, summed over the rings, is read from K1's score:
it is the score of each with itself, less the two cross scores. -/
theorem the_size_of_a_difference_of_numbers_is_read_from_the_score (t t' : WayN n → ℤ) :
    ((∑ k, Zsqrtd.norm (numN t k - numN t' k) : ℤ) : GaussianInt) =
      tallyHerm t t - tallyHerm t t' - tallyHerm t' t + tallyHerm t' t' := by
  push_cast
  simp only [tallyHerm, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Zsqrtd.norm_eq_mul_conj, star_sub]
  ring

/-- 2. Numbers whose difference has size nought are one number. -/
theorem numbers_whose_difference_has_size_nought_are_one (x y : Fin n → GaussianInt)
    (h : ((∑ k, Zsqrtd.norm (x k - y k) : ℤ) : GaussianInt) = 0) : x = y := by
  have h0 : ∑ k, Zsqrtd.norm (x k - y k) = 0 := Int.cast_eq_zero.1 h
  have hk := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
    Zsqrtd.norm_nonneg (by norm_num) (x k - y k)).1 h0
  funext k
  exact sub_eq_zero.1 ((Zsqrtd.norm_eq_zero_iff (by norm_num : (-1 : ℤ) < 0) _).1 (hk k (Finset.mem_univ k)))

/-- 3. Tallies of one number have one score with every tally, on either side. -/
theorem tallies_of_one_number_have_one_score (t t' s : WayN n → ℤ) (h : numN t = numN t') :
    tallyHerm t s = tallyHerm t' s ∧ tallyHerm s t = tallyHerm s t' := by
  constructor <;> simp only [tallyHerm, h]

/-- 4. **A step that keeps K1's score keeps one number.** A step on tallies that keeps the score of every two
tallies sends tallies of one number to tallies of one number. -/
theorem a_step_that_keeps_the_score_keeps_one_number (f : (WayN n → ℤ) → (WayN n → ℤ))
    (hf : ∀ t t', tallyHerm (f t) (f t') = tallyHerm t t') (t t' : WayN n → ℤ) (h : numN t = numN t') :
    numN (f t) = numN (f t') := by
  apply numbers_whose_difference_has_size_nought_are_one
  rw [the_size_of_a_difference_of_numbers_is_read_from_the_score]
  simp only [hf]
  rw [(tallies_of_one_number_have_one_score t t' t h).1, (tallies_of_one_number_have_one_score t t' t' h).1]
  ring

/-- 5. Along any run of steps that each keep the score, tallies of one number stay of one number. -/
theorem along_a_run_of_steps_that_keep_the_score_one_number_stays_one_number {S : Type*}
    (act : S → (WayN n → ℤ) → (WayN n → ℤ))
    (hkeep : ∀ s t t', tallyHerm (act s t) (act s t') = tallyHerm t t')
    (run : List S) (t t' : WayN n → ℤ) (h : numN t = numN t') :
    numN (run.foldr act t) = numN (run.foldr act t') := by
  induction run with
  | nil => exact h
  | cons s run ih => exact a_step_that_keeps_the_score_keeps_one_number (act s) (hkeep s) _ _ ih

/-- 6. **The holds keep the score.** The knock keeps the score of every two tallies, so every run of knocks
does (record 179: the holds are the four runs of knocks); renaming the rings keeps it too (the master's
`tallyHerm_renamed`). -/
theorem the_knock_and_renaming_the_rings_keep_the_score (t t' : WayN n → ℤ) (σ : Equiv.Perm (Fin n)) :
    tallyHerm (knockedN t) (knockedN t') = tallyHerm t t' ∧
      tallyHerm (fun v : WayN n => t (σ v.1, v.2)) (fun v : WayN n => t' (σ v.1, v.2)) = tallyHerm t t' := by
  refine ⟨?_, APFSib.RenamingOnTallies.tallyHerm_renamed σ t t'⟩
  simp only [tallyHerm, a_knocked_tallys_number_is_i_times]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hI : star (⟨0, 1⟩ : GaussianInt) * ⟨0, 1⟩ = 1 := by decide
  rw [star_mul']
  linear_combination (star (numN t k) * numN t' k) * hI

/-- 7. **One profile for one oriented multiplicity, from steps that keep the score.** Where every step keeps
K1's score and every record reads a tally only through its oriented multiplicity (the oriented-multiplicity
sentence), tallies of one oriented multiplicity read alike after every run: one continuation profile. -/
theorem steps_that_keep_the_score_with_records_reading_only_oriented_multiplicity_give_one_profile
    {S κ : Type*} (act : S → (WayN n → ℤ) → (WayN n → ℤ))
    (hkeep : ∀ s t t', tallyHerm (act s t) (act s t') = tallyHerm t t')
    (ρ : κ → (WayN n → ℤ) → Bool) (hOM : ∀ k, ReadsOnlyOrientedMultiplicity oppN (ρ k))
    (t t' : WayN n → ℤ) (h : omult oppN t = omult oppN t') (run : List S) (k : κ) :
    ρ k (run.foldr act t) = ρ k (run.foldr act t') := by
  apply hOM k
  rw [← APFSib.GaussianFromOM.two_tallies_have_one_number_exactly_when_they_have_one_oriented_multiplicity]
  exact along_a_run_of_steps_that_keep_the_score_one_number_stays_one_number act hkeep run t t'
    ((APFSib.GaussianFromOM.two_tallies_have_one_number_exactly_when_they_have_one_oriented_multiplicity t t').2 h)

/-- 8. **The family ends with no call 7.** With a family's profile read as what the records read after each run
of steps, the ends at one drawing and at one oriented multiplicity hold for families when every step keeps the
score and the records read only oriented multiplicity: no call 7 and no record premise beyond the sentence. -/
theorem where_every_step_keeps_the_score_the_family_ends_hold_with_no_call_7
    {S κ : Type*} (act : S → (WayN n → ℤ) → (WayN n → ℤ))
    (hkeep : ∀ s t t', tallyHerm (act s t) (act s t') = tallyHerm t t')
    (ρ : κ → (WayN n → ℤ) → Bool) (hOM : ∀ k, ReadsOnlyOrientedMultiplicity oppN (ρ k))
    (F F' : FamilyN n) :
    (tallyN F = tallyN F' →
        (fun q : List S × κ => ρ q.2 (q.1.foldr act (tallyN F)) = true) =
          fun q => ρ q.2 (q.1.foldr act (tallyN F')) = true) ∧
      (omult oppN (tallyN F) = omult oppN (tallyN F') →
        (fun q : List S × κ => ρ q.2 (q.1.foldr act (tallyN F)) = true) =
          fun q => ρ q.2 (q.1.foldr act (tallyN F')) = true) :=
  APFSib.MobiusOccupant.CallSeven.one_profile_for_one_oriented_multiplicity_gives_the_ends_with_no_call_7
    oppN tallyN (fun G (q : List S × κ) => ρ q.2 (q.1.foldr act (tallyN G)) = true)
    (fun G G' h => funext fun q => by
      simp only [steps_that_keep_the_score_with_records_reading_only_oriented_multiplicity_give_one_profile
        act hkeep ρ hOM _ _ h q.1 q.2]) F F'

/-- 9. **Control: a step that turns one way over and not its reverse breaks one number.** On one ring, the empty
tally and the tally of a way beside its reverse have one number; turning over the count of that one way gives
them different numbers. So that step does not keep K1's score. -/
theorem a_step_that_turns_one_way_over_breaks_one_number_and_does_not_keep_the_score :
    numN (0 : WayN 1 → ℤ) = numN (fun v : WayN 1 => if v.2 = (false, false) ∨ v.2 = (true, true) then 1 else 0) ∧
      numN (fun v : WayN 1 => if v = (0, false, false) then -(0 : WayN 1 → ℤ) v else (0 : WayN 1 → ℤ) v) ≠
        numN (fun v : WayN 1 => if v = (0, false, false)
          then -(if v.2 = (false, false) ∨ v.2 = (true, true) then 1 else 0)
          else (if v.2 = (false, false) ∨ v.2 = (true, true) then 1 else 0)) ∧
      ¬ ∀ t t' : WayN 1 → ℤ, tallyHerm (fun v : WayN 1 => if v = (0, false, false) then -t v else t v)
          (fun v : WayN 1 => if v = (0, false, false) then -t' v else t' v) = tallyHerm t t' := by
  have h1 : numN (0 : WayN 1 → ℤ) =
      numN (fun v : WayN 1 => if v.2 = (false, false) ∨ v.2 = (true, true) then 1 else 0) := by
    apply gext; intro k
    obtain ⟨p1, p2⟩ := numN_parts (0 : WayN 1 → ℤ) k
    obtain ⟨q1, q2⟩ := numN_parts (fun v : WayN 1 => if v.2 = (false, false) ∨ v.2 = (true, true) then 1 else 0) k
    rw [p1, p2, q1, q2]; simp
  have h2 : numN (fun v : WayN 1 => if v = (0, false, false) then -(0 : WayN 1 → ℤ) v else (0 : WayN 1 → ℤ) v) ≠
      numN (fun v : WayN 1 => if v = (0, false, false)
        then -(if v.2 = (false, false) ∨ v.2 = (true, true) then 1 else 0)
        else (if v.2 = (false, false) ∨ v.2 = (true, true) then 1 else 0)) := by
    intro h
    have := congrArg Zsqrtd.re (congrFun h 0)
    rw [(numN_parts _ 0).1, (numN_parts _ 0).1] at this
    simp at this
  refine ⟨h1, h2, fun hf => h2 ?_⟩
  exact a_step_that_keeps_the_score_keeps_one_number _ hf _ _ h1

end APFSib.MobiusOccupant.ScoreKeepsNumbers
