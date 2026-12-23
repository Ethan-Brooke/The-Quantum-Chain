/-
name: APFAuditor_given_the_four_conditions_on_single_families_the_numbers_are_the_shares_on_every_state_just_when_mass_times_chance_adds_over_families
title: Given the four conditions on single families, the numbers are the shares on every state just when mass times chance adds over families
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 292, checks on the closing theorem and on equal shares, Closet 994fea0da, auditor/292/check, 22 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 criterion: with the four conditions on each single family, mass times chance adds when lists of families are joined, a list of no mass counted as nought, just when the numbers are the shares on every state.
note: A test for an extra premise, and no licence to assume it (Auditor 292). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFAuditor_MassTimesChanceOfAListOfFamilies
import Theorems.Thm_APFAuditor_a_question_certain_on_a_pool_of_families_is_certain_on_each_part_so_the_four_conditions_of_chances_do_not_fix_the_numbers_on_a_pool
import Definitions.Def_APFAuditor_TwoStatesPooledTheirMassesAndTheShareAsAnAnswer

set_option autoImplicit false

namespace APFAuditor.Link292

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

open APFSib.ClosingOnTheOccupant APFAuditor.Mix292

variable {n : ℕ} (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

variable (c : Kept n → Question eps T → ℝ)

theorem live (F : Kept n) (q : Question eps T) :
    total eps T c F.1 q = mass F * c F q := by
  simp only [total, dif_pos F.2]

/-- Necessity and sufficiency, conditional only on the one-family chance assumptions.
    This tests a proposed extra premise, with no admission of that premise. -/
theorem criterion (singletons : ∀ P : Prep n, Chances eps heps T hT (c (alone P)) (alone P)) :
    (∀ A B q, total eps T c (A ++ B) q = total eps T c A q + total eps T c B q) ↔
      (∀ F q, c F q = ans eps T F q) := by
  classical
  let X (A : List (List (Outs n))) (q : Question eps T) := (outerOf A * backOf q.N q.L q.E).trace.re
  have add : ∀ A B q, X (A ++ B) q = X A q + X B q := by
    intro A B q
    simp only [X, outerOf_append, add_mul, trace_add, Complex.add_re]
  have check : ∀ (A : List (List (Outs n))) (q : Question eps T),
      (∀ h, c ⟨A,h⟩ q = ans eps T ⟨A,h⟩ q) → total eps T c A q = X A q := by
    intro A q ha
    by_cases h : ∃ P ∈ A, famNum P ≠ 0
    · rw [total, dif_pos h, ha h, weighted eps heps T hT]
    · have z : outerOf A = 0 := by
        clear ha
        push Not at h
        induction A with
        | nil => simp [outerOf]
        | cons P A ih =>
          rw [outerOf_cons, h P (by simp), ih (fun a ha' => h a (by simp [ha']))]
          simp
      simp [total, h, X, z]
  constructor
  · intro rule F q
    have s : ∀ A, total eps T c A q = X A q := by
      intro A
      induction A with
      | nil => exact check [] q (by simp)
      | cons P A ih =>
        have base : total eps T c [P] q = X [P] q := by
          apply check
          intro h
          have pos : famNum P ≠ 0 := by simpa using h
          exact there_are_no_other_chances eps heps T hT ⟨P,pos⟩ _ (singletons _) q
        exact (rule [P] A q).trans ((congrArg₂ (· + ·) base ih).trans (add [P] A q).symm)
    have b := s F.1
    rw [live] at b
    exact mul_left_cancel₀ (outerOf_big F.2).ne' (b.trans (weighted eps heps T hT F q).symm)
  · intro eq A B q
    have p : ∀ D, total eps T c D q = X D q := fun D => check D q (fun _ => eq _ q)
    rw [p, p, p, add]

end APFAuditor.Link292
