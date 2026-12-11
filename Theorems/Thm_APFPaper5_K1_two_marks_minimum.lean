/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-13; not gated, not reviewed)
name: APFPaper5_K1_two_marks_minimum
title: One record alone carries nothing that survives reading its distinctions the other way; two records carry the number of distinctions on which they are opposed, and nothing else
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's statement of 2026-11-13 18:21 HST ("Records come in pairs because one mark has no
 meaning, and two marks bring the distance between. Two marks is the minimum").
 Def_APFPaper5_K1_RegionSymmetries. Thm_APFPaper5_K1_rearrangement.
consumes_inputs: none.
statement: (overlap_rename) reading distinctions the other way keeps the overlap of any two alignments.
 (one_record_carried_to_any_other) any alignment is carried to any other by reading some distinctions the
 other way. (one_record_has_no_meaning) so any quantity of one alignment that is unchanged by reading
 distinctions the other way takes the same value at every alignment. (overlap_opposite_right,
 overlap_opposite_left, overlap_comm) the overlap with the opposite alignment is the negative.
 (two_records_bring_the_distance) for a nonempty family the overlap of a pair is kept by rearranging and by
 reading the other way, and it is not the same for every pair. (pairs_alike_of_equal_oppositions) two pairs
 opposed on equally many distinctions are carried one to the other by a rearrangement followed by reading
 some distinctions the other way.
reading: with the name of a side taken as a convention, one record has no content of its own; a pair has
 exactly one: how many distinctions they are opposed on. Two is the least number of records that carries
 anything.
not_claimed: that the name of a side is a convention (supplied; if a side is physically marked, one record
 carries the number on each side); that this is what the author means by a mark; the rate; anything
 continuous.
-/
import Theorems.Thm_APFPaper5_K1_rearrangement
import Mathlib.Logic.Equiv.Fintype

set_option autoImplicit false

namespace APFPaper5.K1

theorem side_rename_mul (a x y : Bool) :
    side (xor a x) * side (xor a y) = side x * side y := by
  cases a <;> cases x <;> cases y <;> simp [side]

theorem overlap_rename {D : Type*} (S : Finset D) (f v w : D → Bool) :
    overlapOn S (rename f v) (rename f w) = overlapOn S v w :=
  Finset.sum_congr rfl (fun d _ => side_rename_mul (f d) (v d) (w d))

theorem bool_back (a b : Bool) : xor (xor a b) a = b := by
  cases a <;> cases b <;> rfl

theorem one_record_carried_to_any_other {D : Type*} (v w : D → Bool) :
    ∃ f : D → Bool, rename f v = w :=
  ⟨fun d => xor (v d) (w d), funext (fun d => bool_back (v d) (w d))⟩

theorem one_record_has_no_meaning {D A : Type*} (F : (D → Bool) → A)
    (hF : ∀ f v : D → Bool, F (rename f v) = F v) (v w : D → Bool) : F v = F w := by
  obtain ⟨f, rfl⟩ := one_record_carried_to_any_other v w
  exact (hF f v).symm

theorem overlap_comm {D : Type*} (S : Finset D) (v w : D → Bool) :
    overlapOn S v w = overlapOn S w v :=
  Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem overlap_opposite_right {D : Type*} (S : Finset D) (v w : D → Bool) :
    overlapOn S v (opposite w) = - overlapOn S v w := by
  unfold overlapOn opposite
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun d _ => by rw [side_not]; ring)

theorem overlap_opposite_left {D : Type*} (S : Finset D) (v w : D → Bool) :
    overlapOn S (opposite v) w = - overlapOn S v w := by
  rw [overlap_comm, overlap_opposite_right, overlap_comm]

theorem two_records_bring_the_distance {D : Type*} [Fintype D] [Nonempty D] :
    (∀ f v w : D → Bool,
      overlapOn Finset.univ (rename f v) (rename f w) = overlapOn Finset.univ v w) ∧
    (∀ (sigma : D ≃ D) (v w : D → Bool),
      overlapOn Finset.univ (rearrange sigma v) (rearrange sigma w) = overlapOn Finset.univ v w) ∧
    ∀ v : D → Bool, overlapOn Finset.univ v v ≠ overlapOn Finset.univ v (opposite v) := by
  refine ⟨fun f v w => overlap_rename _ f v w, fun sigma v w => overlap_rearrange sigma v w, ?_⟩
  intro v h
  rw [overlap_opposite_right, overlap_of_same_alignment] at h
  have hc : (0 : ℝ) < ((Finset.univ : Finset D).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr Finset.univ_nonempty)
  linarith

theorem bool_carry (a b a' b' : Bool) (h : (a ≠ b) ↔ (a' ≠ b')) :
    xor (xor a a') b = b' := by
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp at h ⊢

theorem pairs_alike_of_equal_oppositions {D : Type*} [Fintype D] [DecidableEq D]
    (v w v' w' : D → Bool)
    (h : Fintype.card {d : D // v' d ≠ w' d} = Fintype.card {d : D // v d ≠ w d}) :
    ∃ (sigma : D ≃ D) (f : D → Bool),
      rename f (rearrange sigma v) = v' ∧ rename f (rearrange sigma w) = w' := by
  let e : {d : D // v' d ≠ w' d} ≃ {d : D // v d ≠ w d} := Fintype.equivOfCardEq h
  refine ⟨e.extendSubtype, fun d => xor (v (e.extendSubtype d)) (v' d), ?_, ?_⟩
  · exact funext (fun d => bool_back (v (e.extendSubtype d)) (v' d))
  · funext d
    refine bool_carry (v (e.extendSubtype d)) (w (e.extendSubtype d)) (v' d) (w' d)
      ⟨fun h1 => ?_, fun hd => e.extendSubtype_mem d hd⟩
    intro hd
    exact e.extendSubtype_not_mem d (fun hne => hne hd) h1

end APFPaper5.K1
