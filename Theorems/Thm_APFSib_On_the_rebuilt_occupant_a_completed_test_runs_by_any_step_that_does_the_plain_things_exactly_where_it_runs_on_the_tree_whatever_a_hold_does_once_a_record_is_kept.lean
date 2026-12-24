/-
name: APFSib_On_the_rebuilt_occupant_a_completed_test_runs_by_any_step_that_does_the_plain_things_exactly_where_it_runs_on_the_tree_whatever_a_hold_does_once_a_record_is_kept
title: On the rebuilt occupant a completed test runs by any step that does the plain things exactly where it runs on the tree, whatever a hold does once a record is kept
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the kept record tested (Closet sib/Research/The_kept_record_tested_2026-12-23), 23 December 2026, 19:20. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 after_holds, drawings, a_test_runs_where_it_did, and_can_follow_where_it_did.
note: Holds first and then drawings. The sentence on a kept record stays in the count (BASIS 74). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_AnyStepOnTheRebuiltOccupantThatDoesThePlainThings

set_option autoImplicit false

namespace APFSib.AnyStep

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies

open APFSib.K2OnTheOccupant APFSib.K2FixedClose

variable {M : Made}

/-- With nothing kept, holds first and then a word: the holds all run, keep nothing, and the word runs from there. -/
theorem after_holds (s : Steps M) {n : ℕ} (l : List (Hold n)) (v : Word Fr n n) (x y : StM M n) (hx : x.2 = ∅) :
    Executes s.R (after l v) x y ↔ Executes s.R v (ringsAfter M l x.1, ∅) y := by
  induction l generalizing x with
  | nil =>
    have : x = (ringsAfter M [] x.1, ∅) := Prod.ext rfl hx
    rw [← this]; rfl
  | cons h l ih =>
    have step : ∀ z, s.R n n (Fr.hold (lift h)) x z → z = (M.act n (lift h) x.1, ∅) := fun z r =>
      Prod.ext (s.does _ _ _ r) (s.keepsNone _ _ _ hx r)
    constructor
    · rintro ⟨z, r, t⟩
      rw [step z r] at t
      exact (ih (M.act n (lift h) x.1, ∅) rfl).1 t
    · intro t
      obtain ⟨z, r⟩ := s.runs (lift h) x hx
      refine ⟨z, r, ?_⟩
      rw [step z r]
      exact (ih (M.act n (lift h) x.1, ∅) rfl).2 t

/-- Drawings alone run exactly where every one of their outputs reads marked. -/
theorem drawings (s : Steps M) {n : ℕ} (L : List (Rd n)) (x : StM M n) :
    (∃ y, Executes s.R (drawAll L) x y) ↔ ∀ o ∈ L, readAgainst (M.outs n x.1) o = true := by
  induction L generalizing x with
  | nil => exact ⟨fun _ o ho => absurd ho List.not_mem_nil, fun _ => ⟨x, rfl⟩⟩
  | cons o L ih =>
    constructor
    · rintro ⟨y, z, r, t⟩ o' ho'
      rcases List.mem_cons.1 ho' with rfl | h'
      · exact (s.drawnWhereMarked o' x).1 ⟨z, r⟩
      · have := (ih z).1 ⟨y, t⟩ o' h'
        rwa [s.leaves o x z r] at this
    · intro h
      obtain ⟨z, r⟩ := (s.drawnWhereMarked o x).2 (h o List.mem_cons_self)
      obtain ⟨y, t⟩ := (ih z).2 fun o' h' => by rw [s.leaves o x z r]; exact h o' (List.mem_cons_of_mem _ h')
      exact ⟨y, z, r, t⟩

/-- **1. A completed test runs, by any such step, exactly where it runs on the tree.** -/
theorem a_test_runs_where_it_did (s : Steps M) {n : ℕ} (l : List (Hold n)) (S : Finset (Rd n)) (x : StM M n) (hx : x.2 = ∅) :
    (∃ y, Executes s.R (testWord l S) x y) ↔ ∃ y, Executes (stepM M) (testWord l S) x y := by
  have h : ∀ s : Steps M, (∃ y, Executes s.R (testWord l S) x y) ↔ ∀ o ∈ S.toList, readAgainst (M.outs n (ringsAfter M l x.1)) o = true :=
    fun s => (exists_congr fun y => after_holds s l _ x y hx).trans (drawings s _ _)
  exact (h s).trans (h (theTrees M)).symm

theorem and_can_follow_where_it_did (s : Steps M) (e : NNReal) (C : ℕ → NNReal) {n : ℕ} (l : List (Hold n)) (S : Finset (Rd n)) (x : StM M n)
    (hx : x.2 = ∅) : CtOf s e C n x ⟨n, testWord l S⟩ ↔ CtM M e C n x ⟨n, testWord l S⟩ :=
  and_congr (a_test_runs_where_it_did s l S x hx) Iff.rfl

end APFSib.AnyStep
