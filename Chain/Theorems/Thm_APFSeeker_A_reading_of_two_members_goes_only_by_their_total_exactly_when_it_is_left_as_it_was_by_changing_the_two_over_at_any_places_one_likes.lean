/-
name: APFSeeker_A_reading_of_two_members_goes_only_by_their_total_exactly_when_it_is_left_as_it_was_by_changing_the_two_over_at_any_places_one_likes
title: A reading of two members goes only by their total exactly when it is left as it was by changing the two over at any places one likes
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 376, what a completed family keeps of its members (Closet seeker/376), 23 December 2026, 16:12. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 unchanged, collect, criterion, localRule: no sum or limit is asked of the reading.
note: P11 is not claimed derived and stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TwoMembersChangedOverAtSomePlacesAndNotAtOthers
import Theorems.Thm_APFSeeker_To_count_the_marks_of_two_members_at_each_place_one_at_least_and_both_keeps_of_the_two_just_their_total
import Definitions.Def_APFSeeker_TwoMembersBundledAsOneAtLeastAndBothAtEachPlace

set_option autoImplicit false

noncomputable section

namespace Seeker.Raw376

open Seeker.Raw375

open Seeker.Raw374

open APFB01 (physicalClass PhysicalState)

open Astra.OriginalMergeScope (blocks)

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

theorem unchanged (p : Outs n × Outs n) (f : Outs n) :
    together (switch f p) = together p := by
  apply (loss (switch f p).1 (switch f p).2 p.1 p.2).mp
  apply Prod.ext <;> funext i <;> cases eq : f i <;> simp [bundle,switch,eq,Bool.and_comm,Bool.or_comm]

theorem collect (p : Outs n × Outs n) :
    switch (fun i => p.2 i && !p.1 i) p = bundle p.1 p.2 := by
  have f (a b : Bool) :
      (if b && !a then b else a) = (a || b) ∧ (if b && !a then a else b) = (a && b) := by
    cases a <;> cases b <;> decide
  exact Prod.ext (funext fun i => (f (p.1 i) (p.2 i)).1)
    (funext fun i => (f (p.1 i) (p.2 i)).2)

/-- Exact criterion, with no algebra or continuity assumption on the later reading. -/
theorem criterion {A : Type*} (F : Outs n × Outs n → A) :
    (∀ p q, together p = together q → F p = F q) ↔
    (∀ f p, F (switch f p) = F p) := by
  constructor
  · exact fun h f p => h _ _ (unchanged p f)
  · intro h p q e
    have k (a : Outs n × Outs n) : F (bundle a.1 a.2) = F a := by rw [← collect a]; exact h _ _
    rw [← k p,← k q,(loss _ _ _ _).mpr e]

theorem localRule {A D : Type*} (F : Outs n × Outs n → A)
    (g : (Fin n × Bool) → Bool → Bool → D)
    (sym : ∀ i a b, g i a b = g i b a)
    (noOther : ∀ p q, (∀ i, g i (p.1 i) (p.2 i) = g i (q.1 i) (q.2 i)) → F p = F q) :
    ∀ p q, together p = together q → F p = F q := by
  apply (criterion F).mpr
  intro f p
  apply noOther
  intro i
  cases e : f i
  · simp [switch,e]
  · simp only [switch,e,if_true]; exact sym _ _ _

end Seeker.Raw376
