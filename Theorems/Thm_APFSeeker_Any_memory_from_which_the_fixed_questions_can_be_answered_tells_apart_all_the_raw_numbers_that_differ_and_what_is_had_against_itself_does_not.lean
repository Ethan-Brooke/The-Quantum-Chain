/-
name: APFSeeker_Any_memory_from_which_the_fixed_questions_can_be_answered_tells_apart_all_the_raw_numbers_that_differ_and_what_is_had_against_itself_does_not
title: Any memory from which the fixed questions can be answered tells apart all the raw numbers that differ, and what is had against itself does not
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 374 (Closet seeker/374), 23 December 2026, 15:05. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 loop, records, necessary, fixed: the memory may be of any kind.
note: P11 stays counted. That the carrier of the count is this memory is not shown.  No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_APreparationComparedWithItselfAfterEveryRun
import Theorems.Thm_APFSeeker_A_fixed_list_of_twice_n_questions_tells_every_vector_from_every_other_and_the_finite_preparations_come_as_near_as_asked_to_each
import Definitions.Def_APFSeeker_TheFixedListOfQuestionsAndItsAnswers

set_option autoImplicit false

noncomputable section

namespace Seeker.Raw374

open Seeker.Bill367

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt

open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

open Seeker.Bill369

open Seeker.Bill370 APFSib.K2OneRun Astra.MergeReread Seeker.Link371 Seeker.Find372

open APFOne (gTwo cap)

open Seeker.Raw373

variable {n : ℕ} (δ : NNReal) (C : ℕ → NNReal) (hC : ∀ g, δ * (2 * g : ℕ) ≤ C g) (hd : 0 < δ)

include hd hC in
theorem loop (j : Rd n) (p : RawBatch n) (w : List (RMove n)) :
    self δ j p w = tally w (number δ C j p) (number δ C j p) :=
  (Find372.one ofMarks δ C hC j w (readList p) (readList p)).trans
    (normalized ofMarks δ C hC hd j w (readList p) (readList p))

include hd hC in
theorem records (j : Rd n) (p q : RawBatch n) :
    self δ j p = self δ j q ↔ Rotates (number δ C j p) (number δ C j q) := by
  rw [funext_iff,← shadow]
  simp only [loop δ C hC hd]

include hd hC in
theorem necessary (j : Rd n) {S : Type*} (mem : RawBatch n → S)
    (response : S → Rd n → ℝ) (works : ∀ p, response (mem p) = askPanel δ j p)
    {p q : RawBatch n} (h : mem p = mem q) : number δ C j p = number δ C j q :=
  (identify δ C hC hd j p q).mp (by rw [← works, ← works, h])

include hd hC in
theorem reduced (j : Rd n) {S : Type*} (mem : RawBatch n → S)
    (response : S → Rd n → ℝ) (works : ∀ p, response (mem p) = askPanel δ j p)
    (minimal : ∀ p q, response (mem p) = response (mem q) → mem p = mem q) :
    ∃ e : Set.range mem ≃ Set.range (number δ C j),
      ∀ p, (e ⟨mem p,p,rfl⟩).1 = number δ C j p := by
  let f := number δ C j
  have rel (p q) : mem p = mem q ↔ f p = f q := by
    constructor
    · exact necessary δ C hC hd j mem response works
    · intro eq
      apply minimal
      rw [works,works]
      exact (identify δ C hC hd j p q).mpr eq
  choose g hg using fun s : Set.range mem => s.property
  let t : Set.range mem → Set.range f := fun s => ⟨f (g s),g s,rfl⟩
  have tt (p) : (t ⟨mem p,p,rfl⟩).val = f p := (rel _ _).mp (hg _)
  have inj : Function.Injective t := by
    intro u v h
    apply Subtype.ext
    rw [← hg u,← hg v]
    exact (rel _ _).mpr (congrArg Subtype.val h)
  have surj : Function.Surjective t := by
    rintro ⟨_,p,rfl⟩
    exact ⟨⟨mem p,p,rfl⟩,Subtype.ext (tt p)⟩
  exact ⟨Equiv.ofBijective t ⟨inj,surj⟩,tt⟩

/-- A nonzero number carries the entire orbit when the external test is fixed. -/
theorem fixed (j : Rd n) (x : Fin n → ℂ) (hx : x ≠ 0) :
    Function.Injective (fun u : ℂ => panelRead j (u • x)) := by
  intro a b h
  have e := (separates j) h
  by_contra ne
  apply hx
  funext i
  have q : a * x i = b * x i := congrFun e i
  exact (mul_eq_zero.mp (show (a - b) * x i = 0 by rw [sub_mul,q,sub_self])).resolve_left (sub_ne_zero.mpr ne)

end Seeker.Raw374
