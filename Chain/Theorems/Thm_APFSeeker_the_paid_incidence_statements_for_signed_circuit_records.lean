/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 140
name: APFSeeker_the_paid_incidence_statements_for_signed_circuit_records
title: Paid incidence in the signed circuit records
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 140, PaidIncidence140.lean and its original source and build records.
statement: The original tested run and its full admission/history remain in the statement. The accounting equivalence alone does not identify a field or execute its face reading.
-/
import Definitions.Def_APFSeeker_ThePaidIncidenceForSignedCircuitRecords

set_option autoImplicit false

namespace Seeker.PaidIncidence140

open APFOne APFOne.TurnWriter

open APFOne.TicksBeforePair (site)

open APFPaper6.TiedGrid (Rc pairRec)

open APFOne.SibsFluxClosure (LinksQ)

open APFOne.TubesInSpace (K3 corner3)

open Seeker.Dispatch (keys)

open Seeker.Incidence139

/-- Exact grid summand of the complete original resource union. -/
theorem paidGrid (r : Rc) : inlE gTwo r ∈ keys ↔ r = pairKey := by
  rw [show keys = resource gTwo (pKeepTwo site).val from rfl, ServingMotion.original_records]
  simp [inlE, inrE, pairKey]

/-- Necessary and sufficient original-grid price binding. No H3 or plane restriction. -/
theorem exactLocal (L : LinksQ) :
    K3 (squareFlux L) ↔ covered L ∧ ∃ read, localReading L read := by
  constructor
  · intro h
    refine ⟨fun p => (h p).exists, fun _ => pairKey,
      fun _ _ _ => (paidGrid _).mpr rfl, ?_⟩
    intro p a b ha hb _
    exact meetingForcesSame h p a b ha hb
  · rintro ⟨cover, read, paid, distinguish⟩ p
    obtain ⟨a, ha⟩ := cover p
    refine ⟨a,ha,?_⟩
    intro b hb
    exact distinguish p b a hb ha
      (((paidGrid _).mp (paid p b hb)).trans ((paidGrid _).mp (paid p a ha)).symm)

/-- Dropping local separation, coverage and payment alone permit four same-hand
faces at every place, even with native cube closure. -/
theorem paidAliases :
    APFOne.TubesInSpace.closure (squareFlux dense) ∧ covered dense ∧
    (∃ read : Face → Rc, ∀ p a, incident dense p a → inlE gTwo (read a) ∈ keys) ∧
    ¬ ∃ read, localReading dense read := by
  have cov : covered dense := fun p =>
    ⟨(2,p),(denseIncidences p 2 p).mpr ⟨rfl,rfl,Or.inl rfl,Or.inl rfl⟩⟩
  exact ⟨denseClosed,cov,⟨fun _ => pairKey,fun _ _ _ => (paidGrid _).mpr rfl⟩,
    fun h => denseFailsK3 ((exactLocal dense).mpr ⟨cov,h⟩)⟩

/-- A global injection over all active faces would exclude even the known K3
solution. Two distinct active sparse faces, away from one another, suffice. -/
theorem sparseNotGloballyInjective :
    K3 (squareFlux sparse) ∧ ¬ ∃ read : Face → Rc,
      (∀ a, squareFlux sparse a.1 a.2 ≠ 0 → inlE gTwo (read a) ∈ keys) ∧
      Set.InjOn read {a | squareFlux sparse a.1 a.2 ≠ 0} := by
  refine ⟨sparseMeetsK3, ?_⟩
  rintro ⟨read, paid, distinguish⟩
  let a : Face := (2,0,0,0)
  let b : Face := (2,2,0,0)
  have ha : squareFlux sparse a.1 a.2 ≠ 0 := by rw [sparseFlux]; decide
  have hb : squareFlux sparse b.1 b.2 ≠ 0 := by rw [sparseFlux]; decide
  have same := distinguish (x₁ := a) (by exact ha) (x₂ := b) (by exact hb)
    (((paidGrid _).mp (paid a ha)).trans ((paidGrid _).mp (paid b hb)).symm)
  exact (by decide : a ≠ b) same

/-- For any finite nonempty batch, count all different faces and all different
grid addresses that would be billed for them. If each proposed grid address
already belongs to the original complete bill, the latter count is exactly one
and the union bill stays literally unchanged. Equality of the two counts is
equivalent to the batch having a single member. -/
theorem finitePrice (faces : Finset Face) (read : Face → Rc) (nonempty : faces.Nonempty)
    (paid : ∀ a ∈ faces, inlE gTwo (read a) ∈ keys) :
    posted faces read = {inlE gTwo pairKey} ∧ keys ∪ posted faces read = keys ∧
    (faces.card = (posted faces read).card ↔ faces.card = 1) := by
  classical
  obtain ⟨first,hfirst⟩ := nonempty
  have one : posted faces read = {inlE gTwo pairKey} := by
    ext r
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      rw [(paidGrid _).mp (paid a ha)]
      exact Finset.mem_singleton_self _
    · intro h
      have eq := Finset.mem_singleton.mp h
      subst r
      apply Finset.mem_image.mpr
      exact ⟨first, hfirst, congrArg (inlE gTwo) ((paidGrid _).mp (paid first hfirst))⟩
  refine ⟨one, ?_, ?_⟩
  · rw [one]
    apply Finset.union_eq_left.mpr
    exact Finset.singleton_subset_iff.mpr ((paidGrid _).mpr rfl)
  · simp [one]

/-- The original tested run and its full admission/history remain in the statement.
The accounting equivalence alone does not identify a field or execute its face reading. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2)
    (L : LinksQ) :
    HeldGrid138.OriginalRun C hr b k ∧
    (K3 (squareFlux L) ↔ covered L ∧ ∃ read, localReading L read) :=
  ⟨(HeldGrid138.named C hc hr b k).1,exactLocal L⟩

end Seeker.PaidIncidence140
