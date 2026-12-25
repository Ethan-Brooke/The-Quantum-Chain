/-
name: APFSib_WhatIsStillInHoldOnceSomeOutputsOfAContextAreRecorded
title: What is still in hold once some outputs of a context are recorded
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, carried on the author's word of 24 December, 18:11 ("land all that should go in"), after the Auditor passed it as a companion. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: Leaves, Open, afterRecords, onTheRest, Has. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSib_The_drawn_example_and_the_sixteen_are_in_the_class_and_two_of_the_sixteen_side_by_side_are_in_it_though_they_cannot_test_every_state

set_option autoImplicit false

namespace APFSib.ItsOwnStates

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFBuilder.K1Closed

open APFSib.HeldRingWorld hiding D

open APFBuilder.OccupantRebuilt APFSib.K1Experiments APFSib.K1FromTheTable Matrix APFSib.K2OnTallies

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike through

open APFSib.K2FixedClose hiding paidAt paidAt_eq shareAt

open APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open APFSib.ClosingOnTheOccupant hiding share Question Asked Change paid sound fragment changes the_bills_say the_share_is_a_trace every_channel_is_approached every_measurement_is_approached every_change_is_a_channel the_far_end_as_ruled the_two_members_compose shares_of_each_multiply

open APFSib.EveryContext APFSib.AnyContext

open APFSib.DrawnOccupant (DataRun Settled' data testsOf they_test MarksAll settled_by_the_readings)

open APFSib.StandsFor (Own nothing words one_matrix own_of own_family words_there nothing_num sum_times one_effect effect_herm rests_goes_with_effects)

open APFSib.FewerMoves (run_form)

open scoped ComplexOrder

variable {n k : ℕ} {F : Context n} {K : Finset (Rd n)}

/-- a run of the context's own that leaves every recorded output as it was, on every state -/
def Leaves (u : Own F) (K : Finset (Rd n)) : Prop := ∀ x : F.X, ∀ i ∈ K, F.reads (F.run u.steps x) i = F.reads x i

/-- nothing of this ring is recorded -/
def Open (K : Finset (Rd n)) (r : Fin n) : Prop := ∀ b, (r, b) ∉ K

/-- **What is still in hold once the outputs `K` are recorded** as they read at `x₀`: the states that read so there, the rings with nothing recorded, and the runs that can still be done -/
def afterRecords (F : Context n) (K : Finset (Rd n)) (e : Fin k ≃ {r : Fin n // Open K r}) (x₀ : F.X) : Context k where
  X := {x : F.X // ∀ i ∈ K, F.reads x i = F.reads x₀ i}
  reads x := fun q => F.reads x.1 ((e q.1).1, q.2)
  every o := by
    classical
    obtain ⟨x, hx⟩ := F.every fun i => if h : Open K i.1 then o (e.symm ⟨i.1, h⟩, i.2) else F.reads x₀ i
    refine ⟨⟨x, fun i hi => ?_⟩, ?_⟩
    · rw [hx]; exact dif_neg fun c => c i.2 hi
    · funext q; simp only [hx]; rw [dif_pos (e q.1).2]; simp
  Step := {u : Own F // Leaves u K}
  does u x := ⟨F.run u.1.steps x.1, fun i hi => (u.2 x.1 i hi).trans (x.2 i hi)⟩

variable {e : Fin k ≃ {r : Fin n // Open K r}} {x₀ : F.X}

/-- the matrix of a run on the rings that are left -/
noncomputable def onTheRest (e : Fin k ≃ {r : Fin n // Open K r}) (M : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin k) (Fin k) ℂ := M.submatrix (fun q => (e q).1) fun q => (e q).1

variable (F) in
/-- a run of its own has this matrix -/
def Has (M : Matrix (Fin n) (Fin n) ℂ) : Prop := ∃ u : Own F, ract u.word = M

end APFSib.ItsOwnStates
