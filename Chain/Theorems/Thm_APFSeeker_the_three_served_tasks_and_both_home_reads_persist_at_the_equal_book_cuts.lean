/-
APF Foundation Ledger — private research, Seeker 202
name: APFSeeker_the_three_served_tasks_and_both_home_reads_persist_at_the_equal_book_cuts
title: Any field with the very same book and mark memory retains all three carried task families
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 200 and 201, original tied grid, pair writers and Sib's two-member relay.
statement: Any field with the very same book and mark memory retains all three carried task families. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_first_new_making_after_the_join_carries_the_two_families_to_one_entire_room

set_option autoImplicit false

namespace Seeker.Shared202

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
open Seeker.Clock200 Seeker.Flanks201

theorem allThree (C : NNReal) (hr : Respects C) (F : JField) (p : V3) (h : src p) :
    (⟨gTwo,alignTwo C hr p⟩ ∈ actualJointTwo C hr p) ∧
    servedAt C hr p (carry other F) ∧
    Seeker.Return.cls C (carry other F) ≠ (alignTwo C hr p).carrier := by
  let z := act (writer hub) (carry s2 (fly (left s2.1.2)))
  have a := afterMake C hr p h z fifthKey F fifthEntry
  exact ⟨Set.mem_singleton _,a.1,a.2.2.1⟩

theorem comparison (C : NNReal) (hr : Respects C) (b : Bool) (p : V3) (h : src p) :
    (⟨gTwo,alignTwo C hr p⟩ ∈ actualJointTwo C hr p) ∧
    servedAt C hr p ready ∧ servedAt C hr p (flank b) ∧
    servedAt C hr p (readEnd b) ∧ servedAt C hr p common := by
  exact ⟨Set.mem_singleton _,(allThree C hr again p h).2.1,(allThree C hr (field b) p h).2.1,
    (allThree C hr (right (field b)) p h).2.1,(allThree C hr (tickSecond 0 gathered) p h).2.1⟩

theorem noPair (decode : Room → Num4 × Num4) :
    ¬ ∀ b, decode common = members (field b) := by
  intro h
  exact parts.2.2 true ((h true).symm.trans (h false))

theorem baseRuns {s : Bool} (b : Bool) (e : Executes step Coupling.trial (launch s) s0) :
    Executes step (together b) (launch s) common ∧
    Executes step (apart b) (launch s) (readEnd b) := by
  have q := before b e
  exact ⟨(executes_append step _ _ _ _).mpr ⟨flank b,q,merge b⟩,
    (executes_append step _ _ _ _).mpr ⟨flank b,q,onlyRead b⟩⟩

end Seeker.Shared202
