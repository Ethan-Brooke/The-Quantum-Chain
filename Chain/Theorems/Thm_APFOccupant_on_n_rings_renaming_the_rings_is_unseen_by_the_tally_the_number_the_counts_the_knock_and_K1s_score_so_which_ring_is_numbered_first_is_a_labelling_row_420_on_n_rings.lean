/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-12; not gated, not reviewed)
name: APFOccupant_on_n_rings_renaming_the_rings_is_unseen_by_the_tally_the_number_the_counts_the_knock_and_K1s_score_so_which_ring_is_numbered_first_is_a_labelling_row_420_on_n_rings
title: On n rings, renaming the rings is unseen by the tally, the number, the counts, the knock and K1's score, so
 which ring is numbered first is a labelling: row 420 on n rings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author to this seat, 2026-12-12 12:41 Pacific: "yes", to this seat's question of 12:41: type the
 n-ring version of row 420, so that N can be recorded on a theorem. Drawn on: row 420 (the labelling unseen by the
 ends on held rings, two rings; record 119); Sib's row 419, statements 8 to 11; the n-ring context, its tally and
 number; row 570's renaming of rings (permCtx, tallyN_perm, numN_perm); K1's end on n rings (row 906).
status: PROVED as stated. Nothing is derived from the inputs beyond what is stated.
statement: on a context of n rings, rename the rings by a permutation sigma (ring k of the renamed context is ring
 sigma k of the old).
 1. Renaming moves every family's tally by one fixed one-to-one map of ways: a way's ring is renamed and its
    outputs are kept.
 2. So two families hold one tally after a renaming exactly when they hold one tally as numbered.
 3. Renaming reads a family's number in the new order of its rings.
 4. So two families have one number after a renaming exactly when they have one number as numbered.
 5. A count one way at a time, and a count two ways at a time, of a renamed family by a table is the count of the
    family by the table renamed.
 6. Renaming commutes with the knock: knocking every ring of a renamed context is renaming the knocked context,
    and knocking a renamed tally is renaming the knocked tally. So a table the knock keeps renames to a table the
    knock keeps.
 7. K1's score of a test on a preparation, and the reading across the common knock, are unchanged when the test
    and the preparation are renamed together.
 8. Statements 2, 4 and 7 together: which ring is numbered first is unread by the one-tally and one-number ends
    and by K1's end on n rings.
note: Row 420 showed this on two rings, and Sib's row 419 read it, with B01 and the counts, as no fact. This file
 carries the unseen part to n rings. Not shown here: K1 on records on n rings (row 908) and K2's ends, which are
 not in the tree on n rings in a form this file reads.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOccupant_on_the_chains_own_contexts_of_n_held_rings_knocking_one_ring_and_exchanging_rings_act_on_the_places_number_as_matrices_that_generate_every_complex_map
import Theorems.Thm_APFSib_K1s_end_on_n_rings_the_occupants_score_of_a_test_on_a_preparation_meets_K1s_three_hypotheses_and_with_the_reading_across_the_common_knock_is_its_hermitian_product

set_option autoImplicit false

namespace APFOccupant.RenamingUnseen

open APFOccupant.AnyRings APFOccupant.RingWords APFSib.K1OnNRings

variable {n : ℕ}

/-- 1. Renaming moves every family's tally by one fixed one-to-one map of ways. -/
theorem renaming_the_rings_moves_a_familys_tally_by_one_fixed_one_to_one_map_of_ways (σ : Equiv.Perm (Fin n)) :
    ∀ fam : FamilyN n,
      tallyN (fam.map (permCtx σ)) = tallyN fam ∘ (Equiv.prodCongr σ (Equiv.refl (Bool × Bool))) := by
  intro fam
  rw [tallyN_perm]
  rfl

/-- 2. Two families hold one tally after a renaming exactly when they do as numbered. -/
theorem two_families_hold_one_tally_after_a_renaming_exactly_when_they_do_as_numbered
    (σ : Equiv.Perm (Fin n)) (f g : FamilyN n) :
    tallyN (f.map (permCtx σ)) = tallyN (g.map (permCtx σ)) ↔ tallyN f = tallyN g := by
  rw [tallyN_perm, tallyN_perm]
  constructor
  · intro h
    funext v
    simpa using congrFun h (σ.symm v.1, v.2)
  · intro h
    rw [h]

/-- 3. Renaming reads a family's number in the new order of its rings. -/
theorem renaming_the_rings_reads_a_familys_number_in_the_new_order (σ : Equiv.Perm (Fin n)) (fam : FamilyN n) :
    numN (tallyN (fam.map (permCtx σ))) = numN (tallyN fam) ∘ σ := by
  rw [tallyN_perm, numN_perm]
  rfl

/-- 4. Two families have one number after a renaming exactly when they do as numbered. -/
theorem two_families_have_one_number_after_a_renaming_exactly_when_they_do_as_numbered
    (σ : Equiv.Perm (Fin n)) (f g : FamilyN n) :
    numN (tallyN (f.map (permCtx σ))) = numN (tallyN (g.map (permCtx σ))) ↔
      numN (tallyN f) = numN (tallyN g) := by
  rw [renaming_the_rings_reads_a_familys_number_in_the_new_order,
    renaming_the_rings_reads_a_familys_number_in_the_new_order]
  constructor
  · intro h
    funext k
    simpa using congrFun h (σ.symm k)
  · intro h
    rw [h]

/-- 5. The counts of a renamed family by a table are the counts of the family by the table renamed. -/
theorem the_counts_of_a_renamed_family_are_the_counts_of_the_family_by_the_table_renamed
    (σ : Equiv.Perm (Fin n)) (Q : WayN n → WayN n → ℤ) (m : WayN n → ℤ) (fam : FamilyN n) :
    countOneN Q m (fam.map (permCtx σ)) =
        countOneN (fun v v' => Q ((Equiv.prodCongr σ (Equiv.refl (Bool × Bool))).symm v)
          ((Equiv.prodCongr σ (Equiv.refl (Bool × Bool))).symm v'))
          (m ∘ (Equiv.prodCongr σ (Equiv.refl (Bool × Bool))).symm) fam ∧
      countTwoN Q (fam.map (permCtx σ)) =
        countTwoN (fun v v' => Q ((Equiv.prodCongr σ (Equiv.refl (Bool × Bool))).symm v)
          ((Equiv.prodCongr σ (Equiv.refl (Bool × Bool))).symm v')) fam := by
  set e := Equiv.prodCongr σ (Equiv.refl (Bool × Bool)) with he
  have hw : ∀ c : CtxN n, waysN (permCtx σ c) = waysN c ∘ e := by
    intro c; rw [waysN_perm]; rfl
  have key : ∀ (a b : WayN n → ℤ) (r : WayN n → WayN n → ℤ),
      ∑ v, ∑ v', a (e v) * r v v' * b v' =
        ∑ u, ∑ u', a u * r (e.symm u) (e.symm u') * b (e.symm u') := by
    intro a b r
    symm
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Equiv.sum_comp e]
    simp
  constructor
  · unfold countOneN
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun c _ => ?_
    simp only [Function.comp_apply, hw]
    exact key (waysN c) m Q
  · unfold countTwoN
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun c _ => ?_
    simp only [Function.comp_apply, List.map_map]
    congr 1
    refine List.map_congr_left fun c' _ => ?_
    simp only [Function.comp_apply, hw]
    simpa [Function.comp_def] using key (waysN c) (waysN c' ∘ e) Q

/-- 6. Renaming commutes with the knock, on contexts and on tallies. -/
theorem renaming_the_rings_commutes_with_the_knock (σ : Equiv.Perm (Fin n)) (c : CtxN n) (t : WayN n → ℤ) :
    knockCtx (permCtx σ c) = permCtx σ (knockCtx c) ∧
      knockedN (t ∘ Equiv.prodCongr σ (Equiv.refl (Bool × Bool))) =
        knockedN t ∘ Equiv.prodCongr σ (Equiv.refl (Bool × Bool)) :=
  ⟨rfl, rfl⟩

/-- 7. K1's score and the reading across the common knock are unchanged when test and preparation are renamed
together. -/
theorem K1s_score_and_the_reading_across_the_knock_read_no_renaming (σ : Equiv.Perm (Fin n))
    (e p : Fin n → ℂ) :
    score (e ∘ σ) (p ∘ σ) = score e p ∧ acrossKnock (e ∘ σ) (p ∘ σ) = acrossKnock e p := by
  constructor
  · rw [score_eq, score_eq]
    exact Equiv.sum_comp σ (fun i => (star (e i) * p i).re)
  · rw [acrossKnock_eq, acrossKnock_eq]
    congr 1
    exact Equiv.sum_comp σ (fun i => (star (e i) * p i).im)

/-- 8. Which ring is numbered first is unread by the one-tally and one-number ends and by K1's end on n rings. -/
theorem which_ring_is_numbered_first_is_unread_by_these_ends_on_n_rings (σ : Equiv.Perm (Fin n)) :
    (∀ f g : FamilyN n, tallyN (f.map (permCtx σ)) = tallyN (g.map (permCtx σ)) ↔ tallyN f = tallyN g) ∧
      (∀ f g : FamilyN n, numN (tallyN (f.map (permCtx σ))) = numN (tallyN (g.map (permCtx σ))) ↔
        numN (tallyN f) = numN (tallyN g)) ∧
      (∀ e p : Fin n → ℂ, score (e ∘ σ) (p ∘ σ) = score e p ∧ acrossKnock (e ∘ σ) (p ∘ σ) = acrossKnock e p) :=
  ⟨two_families_hold_one_tally_after_a_renaming_exactly_when_they_do_as_numbered σ,
    two_families_have_one_number_after_a_renaming_exactly_when_they_do_as_numbered σ,
    K1s_score_and_the_reading_across_the_knock_read_no_renaming σ⟩

end APFOccupant.RenamingUnseen
