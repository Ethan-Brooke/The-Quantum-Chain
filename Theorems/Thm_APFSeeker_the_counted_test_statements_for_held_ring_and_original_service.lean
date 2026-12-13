/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 138
name: APFSeeker_the_counted_test_statements_for_held_ring_and_original_service
title: Counted test in the held ring and original service
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 138, CountedTest138.lean and its original source and build records.
statement: One of the two counted coordinates is an actual distinguishing native positive test on the two original settled service variants. Charges are kept sets, even on a failed candidate; only the successful alternative is an admitted full history.
-/
import Definitions.Def_APFSeeker_TheCountedTestForHeldRingAndOriginalService

set_option autoImplicit false

open APFPaper1.Continuation APFOne

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge)

open Seeker.Domain089 (context89 afterService89 serveThenSettle89)

open Seeker.Knock132 (after wholeWord)

open Seeker.Families090 (cellTest90 cellTestRuns90)

open Seeker.Pair083 (named83)

open Seeker.Dispatch (Room keys)

namespace Seeker.CountedTest138

private theorem layout (m : Contact.Memory) (k : Fin 2) (q : Bool) :
    (context89 m k).2 (if q then 7 else 3) = LawsOfForm.value (m.2 (cell k q)) := by
  fin_cases k <;> cases q <;> rfl

private theorem cellWitness (s : Room) (k : Fin 2)
    (diff : (context89 (Knock132.afterMem k s.2) k).2 3 ≠ (context89 s.2 k).2 3 ∨
            (context89 (Knock132.afterMem k s.2) k).2 7 ≠ (context89 s.2 k).2 7) :
    ∃ q : Bool, LawsOfForm.value ((after k s).2.2 (cell k q)) ≠
                 LawsOfForm.value (s.2.2 (cell k q)) := by
  rcases diff with h | h
  · refine ⟨false, fun e => h (?_)⟩
    exact (layout (Knock132.afterMem k s.2) k false).trans (e.trans (layout s.2 k false).symm)
  · refine ⟨true, fun e => h (?_)⟩
    exact (layout (Knock132.afterMem k s.2) k true).trans (e.trans (layout s.2 k true).symm)

private theorem opposite (a b : Bool) (h : b ≠ a) : a = true ↔ ¬ b = true := by
  cases a <;> cases b <;> simp_all

private theorem ownAfter (s : Room) (k : Fin 2) (h : ∀ i, LawsOfForm.value (s.2.1 i) = true) :
    ∀ i, LawsOfForm.value ((after k s).2.1 i) = true := by
  have n := APFSib.OriginalReEntry.each_knock_keeps_the_own_cells s.2
  have e : (after k s).2.1 = s.2.1 := by
    fin_cases k
    · exact n.1
    · exact n.2
  rw [e]
  exact h

private theorem bareTask (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    Return.satisfies C hr (afterService89 named83) :=
  (Domain089.namedFirst89 C hc hr b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The complete two-prefix result at an arbitrary candidate cell with different retained bits. -/
private theorem compareAt (x s₀ s₁ : Room) (p₀ p₁ : Word Fr gTwo gTwo) (j : Fin 18)
    (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (r₀ : Executes step p₀ x s₀) (r₁ : Executes step p₁ x s₁)
    (c₀ : charge p₀ = keys) (c₁ : charge p₁ = keys)
    (o₀ : ∀ i, LawsOfForm.value (s₀.2.1 i) = true) (o₁ : ∀ i, LawsOfForm.value (s₁.2.1 i) = true)
    (t₀ : Return.satisfies C hr s₀) (t₁ : Return.satisfies C hr s₁)
    (diff : LawsOfForm.value (s₁.2.2 j) ≠ LawsOfForm.value (s₀.2.2 j)) :
    let u := cellTest90 j
    (InClass C gTwo x ⟨gTwo, p₀.append u⟩ ↔ ¬ InClass C gTwo x ⟨gTwo, p₁.append u⟩) ∧
    charge (p₀.append u) = keys ∧ charge (p₁.append u) = keys ∧
    (∀ ε, Price086.bill86 ε (p₀.append u) = 3 * ε ∧ Price086.bill86 ε (p₁.append u) = 3 * ε) ∧
    keptTaskAndFutures C hr x (p₀.append u) ∧ keptTaskAndFutures C hr x (p₁.append u) := by
  intro u
  have left := Guard138.readAt C hc hr p₀ j r₀ c₀ o₀ t₀
  have right := Guard138.readAt C hc hr p₁ j r₁ c₁ o₁ t₁
  have flip := (left.1.trans (opposite _ _ diff)).trans (not_congr right.1).symm
  exact ⟨flip, left.2.1, right.2.1, fun ε => ⟨left.2.2.1 ε, right.2.2.1 ε⟩,
    left.2.2.2, right.2.2.2⟩

/-- One of the two counted coordinates is an actual distinguishing native positive test
    on the two original settled service variants. Charges are kept sets, even on a failed
    candidate; only the successful alternative is an admitted full history. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2) :
    let x := start site b named83
    HeldGrid138.OriginalRun C hr b k ∧ ∃ q : Bool,
      let u := cellTest90 (cell k q)
      (InClass C gTwo x ⟨gTwo, serveThenSettle89.append u⟩ ↔
       ¬ InClass C gTwo x ⟨gTwo, (wholeWord k).append u⟩) ∧
      charge (serveThenSettle89.append u) = keys ∧
      charge ((wholeWord k).append u) = keys ∧
      (∀ ε, Price086.bill86 ε (serveThenSettle89.append u) = 3 * ε ∧
            Price086.bill86 ε ((wholeWord k).append u) = 3 * ε) ∧
      keptTaskAndFutures C hr x (serveThenSettle89.append u) ∧
      keptTaskAndFutures C hr x ((wholeWord k).append u) := by
  intro x
  let s := afterService89 named83
  have pos := CountedSource138.named C hc hr b k
  obtain ⟨q,diff⟩ := cellWitness s k pos.2
  have r₀ := SharedSuffix138.barePrefix C hc hr b
  have r₁ := SharedSuffix138.knockedPrefix C hc hr b k
  have o₀ := Knock132.ownAtSettlement named83
  have t₀ := bareTask C hc hr b
  exact ⟨pos.1, q, compareAt x s (after k s) serveThenSettle89 (wholeWord k) (cell k q) C hc hr
    r₀.1 r₁.1 r₀.2.1 r₁.2 o₀ (ownAfter s k o₀) t₀ (Knock132.taskAt C hr k named83 t₀) diff⟩

end Seeker.CountedTest138
