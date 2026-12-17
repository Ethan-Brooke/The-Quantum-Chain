/-
APF Foundation Ledger — private research, Seeker 200
name: APFSeeker_the_three_diagonal_arrivals_pass_each_actual_writer_guard
title: Each actual opposed writer projection is nonzero on the diagonal itinerary
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 199 and 145, the original pair book, native clocks and word grammar, APFOne.OneParity.
statement: Each actual opposed writer projection is nonzero on the diagonal itinerary. Original supplied receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_each_diagonal_visit_flies_on_the_native_clocks_and_respects_the_other_coordinate

set_option autoImplicit false

namespace Seeker.Clock200

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond)
open APFPaper6.MarkGrid (ahead behind)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (gainPair madePairF)

theorem field0 : s0.1.2 = onlyAtJ site site (⟨0,0,0,-4⟩,⟨0,4,0,0⟩) := by
  change CornerScalar.field (0,-4) (TwoWaysGrid.tiedAt site) = _
  funext p q
  simp only [CornerScalar.field,TwoWaysGrid.tiedAt,onlyAtJ]
  split <;> rfl

theorem arrival1 : fly (left s0.1.2) hub hub =
    (⟨0,16,-8,0⟩,⟨0,0,0,0⟩) := by
  have m : left (onlyAtJ site site (⟨0,0,0,-4⟩,⟨0,4,0,0⟩)) hub site =
      (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩) := by decide +kernel
  rw [field0,across m]
  decide +kernel

theorem field1 : s1.1.2 = onlyAtJ hub hub (⟨0,0,-8,0⟩,⟨0,0,0,0⟩) := by
  change onlyAtJ hub hub (gainPair false (fly (left s0.1.2) hub hub)) = _
  rw [arrival1]
  rfl

theorem arrival2 : fly (left s1.1.2) north north =
    (⟨0,0,0,0⟩,⟨0,8,48,0⟩) := by
  have m : left (onlyAtJ hub hub (⟨0,0,-8,0⟩,⟨0,0,0,0⟩)) north hub =
      (⟨0,0,0,0⟩,⟨0,0,0,8⟩) := by decide +kernel
  rw [field1,across m]
  decide +kernel

theorem field2 : s2.1.2 = onlyAtJ north north (⟨0,0,0,0⟩,⟨0,8,0,0⟩) := by
  change onlyAtJ north north (gainPair false (fly (left s1.1.2) north north)) = _
  rw [arrival2]
  rfl

theorem arrival3 : fly (left s2.1.2) hub hub =
    (⟨0,48,-8,0⟩,⟨0,0,0,0⟩) := by
  have m : left (onlyAtJ north north (⟨0,0,0,0⟩,⟨0,8,0,0⟩)) hub north =
      (⟨0,8,0,0⟩,⟨0,0,0,0⟩) := by decide +kernel
  rw [field2,across m]
  decide +kernel

theorem field3 : s3.1.2 = onlyAtJ hub hub (⟨0,0,-8,0⟩,⟨0,0,0,0⟩) := by
  change onlyAtJ hub hub (gainPair false (fly (left s2.1.2) hub hub)) = _
  rw [arrival3]
  rfl

end Seeker.Clock200
