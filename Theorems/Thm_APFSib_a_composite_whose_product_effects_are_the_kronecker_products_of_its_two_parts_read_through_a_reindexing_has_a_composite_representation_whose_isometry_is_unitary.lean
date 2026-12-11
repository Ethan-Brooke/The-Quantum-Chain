/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-28; not gated, not reviewed, not filed in the tree)
name: APFSib_a_composite_whose_product_effects_are_the_kronecker_products_of_its_two_parts_read_through_a_reindexing_has_a_composite_representation_whose_isometry_is_unitary
title: A composite whose effects of product form are the Kronecker products of its two parts' effects, read through a reindexing of the corners, has a composite representation (item (v)) whose isometry is the reindexing, and that isometry is unitary (KTensor)
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 14:56 Pacific: "builder has close out plan, follow it"
 (Amendment F, item 2 of Sib's half: composites, item (v) and KTensor, for two ways through the joint). The
 builder's row 104: Composite, CompositeRep, kron and KTensor.
status: Theorems about the SUPPLIED target, for any composite. No world is named; the world's case waits on the
 bridge at one place (Amendment F, the builder's item 2).
statement: in words.
 1. The matrix of a one to one correspondence of corners, one where a corner meets its image and nought elsewhere,
    is an isometry: its adjoint times it is one.
 2. It is unitary: it times its adjoint is one too.
 3. Its adjoint, times any matrix, times it, reads the matrix at the corners the correspondence sends back.
 4. So if a composite's effects of product form are, corner by corner, the Kronecker products of its parts'
    effects read through such a correspondence, it has a composite representation with that matrix as its
    isometry, and KTensor holds of it.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Data.Complex.BigOperators
import Definitions.Def_APFTarget_TheFarEndPaper5sSoundFragmentAndItsFourSaturationConditionsAsNamedFurtherKs
set_option autoImplicit false

open APFTarget

namespace APFSib.Composite


/-- 1. The matrix of a correspondence of corners is an isometry. -/
theorem perm_iso {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] (e : a ≃ b) :
    ct (Matrix.of fun (p : a) (k : b) => if e p = k then (1 : ℂ) else 0) * (Matrix.of fun (p : a) (k : b) => if e p = k then (1 : ℂ) else 0) = 1 := by
  ext k l
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm k)]
  · by_cases h : k = l
    · subst h; simp [ct, Matrix.of_apply]
    · simp [ct, Matrix.of_apply, h, Matrix.one_apply_ne h]
  · intro p _ hp
    have : e p ≠ k := fun h => hp (by rw [← h]; simp)
    simp [ct, Matrix.of_apply, this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- 2. It is unitary. -/
theorem perm_unitary {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] (e : a ≃ b) :
    (Matrix.of fun (p : a) (k : b) => if e p = k then (1 : ℂ) else 0) * ct (Matrix.of fun (p : a) (k : b) => if e p = k then (1 : ℂ) else 0) = 1 := by
  ext p q
  rw [Matrix.mul_apply, Finset.sum_eq_single (e p)]
  · by_cases h : p = q
    · subst h; simp [ct, Matrix.of_apply]
    · have : e q ≠ e p := fun h' => h (e.injective h').symm
      simp [ct, Matrix.of_apply, this, Matrix.one_apply_ne h]
  · intro k _ hk
    simp [ct, Matrix.of_apply, Ne.symm hk]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- 3. Conjugating by it reads a matrix at the corners sent back. -/
theorem perm_conj {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] (e : a ≃ b)
    (M : Matrix a a ℂ) (k l : b) :
    (ct (Matrix.of fun (p : a) (k : b) => if e p = k then (1 : ℂ) else 0) * M * (Matrix.of fun (p : a) (k : b) => if e p = k then (1 : ℂ) else 0)) k l =
      M (e.symm k) (e.symm l) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm l)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm k)]
    · simp [ct, Matrix.of_apply]
    · intro p _ hp
      have : e p ≠ k := fun h => hp (by rw [← h]; simp)
      simp [ct, Matrix.of_apply, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro q _ hq
    have : e q ≠ l := fun h => hq (by rw [← h]; simp)
    simp [Matrix.of_apply, this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- 4. A composite of reindexed Kronecker products has a composite representation, and KTensor holds. -/
theorem composite_from_reindexed_kronecker (K : Composite) (RA : SoundRep K.A) (RB : SoundRep K.B)
    (RAB : SoundRep K.AB) (e : Fin RA.n × Fin RB.n ≃ Fin RAB.n)
    (hprod : ∀ a b k l, RAB.e (K.pairEf a b) k l = kron (RA.e a) (RB.e b) (e.symm k) (e.symm l)) :
    ∃ C : CompositeRep K, C.RA = RA ∧ C.RB = RB ∧ C.RAB = RAB ∧ KTensor C :=
  ⟨{ RA := RA, RB := RB, RAB := RAB
     V := Matrix.of fun p k => if e p = k then (1 : ℂ) else 0
     isometry := perm_iso e
     product_effects := fun a b => by
       ext k l
       rw [perm_conj e, hprod] },
    rfl, rfl, rfl, perm_unitary e⟩

end APFSib.Composite
