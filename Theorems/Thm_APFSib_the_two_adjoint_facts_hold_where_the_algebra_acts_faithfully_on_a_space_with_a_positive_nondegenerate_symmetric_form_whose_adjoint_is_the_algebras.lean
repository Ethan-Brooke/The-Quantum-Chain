/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_the_two_adjoint_facts_hold_where_the_algebra_acts_faithfully_on_a_space_with_a_positive_nondegenerate_symmetric_form_whose_adjoint_is_the_algebras
title: The two facts about the adjoint hold where the algebra acts faithfully on a space with a positive nondegenerate symmetric form whose adjoint is the algebra's
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
restated: 2026-12-04, HEADER ONLY, at the builder's report (MSG_builder_051) that the gate refused the header. The name
 line is set to the file's own name, and lines the header lacked are added. No declaration is changed: every
 line from the end of this comment on is the file as it was (sha256 of the file before: 120b3410bdb075c85fed1af8bc2e95dffc483139b6018a753b851d8b60a53e0f).
source: CONSULTED FIRST. The files imported below, and the author's word named in the page of 2026-12-03 that carries this file.
status: Algebra. Nothing here is a world. The setting is the one Paper 5's Supplement gives its envelope at
 lines 642 to 648: a space with a positive nondegenerate symmetric form, an algebra of maps of it, and the
 adjoint defined by the form. The form's own properties are taken here as hypotheses.
statement: in words. A real algebra with an adjoint acts on a real space that is not nought. The space has a
 form that is additive and homogeneous in its first place, symmetric, at least nought on every vector with
 itself, and nondegenerate. The algebra's adjoint is the form's. No element but nought acts as nought.
 1. A vector whose form with itself is nought is nought.
 2. If an element's adjoint times the element is a real multiple of the unit, the multiple is at least nought.
 3. If an element's adjoint times the element is nought, the element is nought.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Data.Real.Star
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace APFSib.AdjointFactsFromAForm

/-- 1. For a symmetric form, additive and homogeneous in its first place, at least nought on every vector
with itself and nondegenerate: a vector whose form with itself is nought is nought. -/
theorem a_positive_nondegenerate_symmetric_form_is_nought_on_no_vector_with_itself_but_nought
    {V : Type*} [AddCommGroup V] [Module ℝ V] (G : V → V → ℝ)
    (hadd : ∀ a b c : V, G (a + b) c = G a c + G b c)
    (hsm : ∀ (t : ℝ) (a c : V), G (t • a) c = t * G a c)
    (hsym : ∀ a b : V, G a b = G b a)
    (hpos : ∀ v : V, 0 ≤ G v v)
    (hnd : ∀ v : V, (∀ w : V, G v w = 0) → v = 0)
    (v : V) (h0 : G v v = 0) : v = 0 := by
  apply hnd
  intro w
  have hexp : ∀ t : ℝ, G (w + t • v) (w + t • v) = G w w + 2 * t * G v w := by
    intro t
    rw [hadd, hsm, hsym w (w + t • v), hsym v (w + t • v), hadd, hsm, hadd, hsm, hsym w v, h0]
    ring
  by_contra hne
  have h := hpos (w + (-(G w w + 1) / (2 * G v w)) • v)
  rw [hexp] at h
  have e : 2 * (-(G w w + 1) / (2 * G v w)) * G v w = -(G w w + 1) := by
    field_simp
  rw [e] at h
  linarith

/-- 2 and 3. The two facts about the adjoint. -/
theorem the_two_adjoint_facts_hold_where_the_algebra_acts_faithfully_on_a_space_with_a_positive_nondegenerate_symmetric_form
    {A V : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [AddCommGroup V] [Module ℝ V] [Module A V]
    [IsScalarTower ℝ A V] (G : V → V → ℝ)
    (hadd : ∀ a b c : V, G (a + b) c = G a c + G b c)
    (hsm : ∀ (t : ℝ) (a c : V), G (t • a) c = t * G a c)
    (hsym : ∀ a b : V, G a b = G b a)
    (hpos : ∀ v : V, 0 ≤ G v v)
    (hnd : ∀ v : V, (∀ w : V, G v w = 0) → v = 0)
    (hadj : ∀ (x : A) (v w : V), G (x • v) w = G v (star x • w))
    (hfaith : ∀ x : A, (∀ v : V, x • v = 0) → x = 0)
    (hV : ∃ v : V, v ≠ 0) :
    (∀ (x : A) (r : ℝ), star x * x = r • (1 : A) → 0 ≤ r) ∧ (∀ x : A, star x * x = 0 → x = 0) := by
  have hdef : ∀ v : V, G v v = 0 → v = 0 :=
    a_positive_nondegenerate_symmetric_form_is_nought_on_no_vector_with_itself_but_nought
      G hadd hsm hsym hpos hnd
  constructor
  · intro x r h
    obtain ⟨v, hv⟩ := hV
    have hvpos : 0 < G v v := lt_of_le_of_ne (hpos v) (fun h0 => hv (hdef v h0.symm))
    have key : G (x • v) (x • v) = r * G v v := by
      rw [hadj, ← mul_smul, h, smul_assoc, one_smul, hsym v (r • v), hsm]
    have h' := hpos (x • v)
    rw [key] at h'
    by_contra hr
    exact absurd h' (not_le.mpr (mul_neg_of_neg_of_pos (not_le.mp hr) hvpos))
  · intro x h
    apply hfaith
    intro v
    apply hdef
    rw [hadj, ← mul_smul, h, zero_smul, hsym v 0]
    have h' := hsm 0 v v
    rw [zero_smul, zero_mul] at h'
    exact h'

end APFSib.AdjointFactsFromAForm
