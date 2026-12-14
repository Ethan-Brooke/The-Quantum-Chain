/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 138
name: APFSeeker_the_guard_statements_for_held_ring_and_original_service
title: Guard in the held ring and original service
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 138, Guard138.lean and its original source and build records.
statement: Both complete candidate words use the same paid keys. At least one and at most one executes; the successful endpoint still serves all of the original task.
-/
import Definitions.Def_APFSeeker_TheGuardForHeldRingAndOriginalService

set_option autoImplicit false

open APFPaper1.Continuation APFOne APFMark.Listed APFMark.Inside

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge charge_append)

open LawsOfForm (value)

open Seeker.Dispatch (Room keys)

open Seeker.Domain089 (afterService89 serveThenSettle89)

open Seeker.Pair083 (named83 reached83)

open Seeker.Knock132 (after nativeWord wholeWord)

open Seeker.Families090 (cellTest90 cellTestRuns90 cellTestKeys90)

open Seeker.Return (satisfies)

open Seeker.Price086 (bill86)

namespace Seeker.Guard138

/-- A single native wire crosses the selected ring's feedback form. -/
theorem crossed (k : Fin 2) (s : Room) :
    (after k s).2.2 (feedbackCell k) = LawsOfForm.Form.cross (s.2.2 (feedbackCell k)) := by
  fin_cases k <;> rfl

/-- This is a positive native read on each attempted endpoint. Precisely one read is admitted. -/
theorem localTest (C : NNReal) (k : Fin 2) (s : Room) :
    (InClass C gTwo s ⟨gTwo,cellTest90 (feedbackCell k)⟩ ↔
      ¬ InClass C gTwo (after k s) ⟨gTwo,cellTest90 (feedbackCell k)⟩) ∧
    charge (cellTest90 (feedbackCell k)) ⊆ keys := by
  refine ⟨?_,cellTestKeys90 _⟩
  rw [cellTestRuns90, cellTestRuns90, crossed]
  cases h : value (s.2.2 (feedbackCell k)) <;> simp [LawsOfForm.value, h]

/-- A complete original prefix preserves the price of the cell test. -/
theorem appendTest {x s : Room} (C : NNReal) (hc : 1 ≤ C) (j : Fin 18) (w : Word Fr gTwo gTwo)
    (run : Executes step w x s) (price : charge w = keys) :
    (InClass C gTwo x ⟨gTwo,w.append (cellTest90 j)⟩ ↔
      InClass C gTwo s ⟨gTwo,cellTest90 j⟩) ∧
    charge (w.append (cellTest90 j)) = keys ∧
    (∀ ε, bill86 ε (w.append (cellTest90 j)) = 3 * ε) := by
  have small := cellTestKeys90 j
  have total : charge (w.append (cellTest90 j)) = keys := by
    rw [charge_append, price, Finset.union_eq_left.mpr small]
  have enough := (ServingMotion.admitted_from_start C hc site Finset.univ).2
  refine ⟨?_,total,Service097.priced97 _ total⟩
  constructor
  · rintro ⟨⟨z, both⟩,_⟩
    obtain ⟨u, first, later⟩ := (executes_append step _ _ _ _).mp both
    have eq := (reached83 _ first).symm.trans (reached83 _ run)
    subst u
    exact ⟨⟨z,later⟩,le_trans (Nat.cast_le.mpr (Finset.card_le_card small)) enough⟩
  · rintro ⟨⟨z,later⟩,_⟩
    refine ⟨⟨z,(executes_append step _ _ _ _).mpr ⟨s,run,later⟩⟩,?_⟩
    change calibration gTwo (charge (w.append (cellTest90 j))) ≤ cap C gTwo
    rw [total]
    exact enough

/-- A successful native positive test preserves the full task wherever both own cells have been drawn. -/
theorem taskAfterTest {s z : Room} (C : NNReal) (hr : Respects C) (j : Fin 18)
    (own : ∀ i, value (s.2.1 i) = true) (met : satisfies C hr s)
    (run : Executes step (cellTest90 j) s z) : satisfies C hr z := by
  have agree : ReturnTest.agrees z s := by
    obtain ⟨u,⟨_,hu⟩,v,⟨allowed,hv⟩,last⟩ := run
    change v = z at last
    subst z
    subst v
    subst u
    refine ⟨rfl,?_,?_⟩
    · intro i
      exact allowed.trans (own i).symm
    · intro t
      exact congrArg value (a_cell_off_the_list_drawn_is_that_cell twoModulators.dims s.2 t)
  have h : Seeker.Return.cls C z = Seeker.Return.cls C s :=
    Quot.sound (ReturnTest.agree_gives_same_profile C _ _ agree)
  intro q hq
  rw [h]
  exact met q hq

/-- Both complete candidate words use the same paid keys. At least one and at most one executes;
the successful endpoint still serves all of the original task. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2) :
    let x := start site b named83
    let _s := afterService89 named83
    let u := cellTest90 (feedbackCell k)
    let w₀ := serveThenSettle89.append u
    let w₁ := (wholeWord k).append u
    (InClass C gTwo x ⟨gTwo,w₀⟩ ↔ ¬ InClass C gTwo x ⟨gTwo,w₁⟩) ∧
    charge w₀ = keys ∧ charge w₁ = keys ∧
    (∀ ε, bill86 ε w₀ = 3 * ε ∧ bill86 ε w₁ = 3 * ε) ∧
    (∀ z, Executes step w₀ x z → satisfies C hr z) ∧
    (∀ z, Executes step w₁ x z → satisfies C hr z) := by
  intro x s u w₀ w₁
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,served,ad,price,_,met,_⟩ :=
    Domain089.namedFirst89 C hc hr b
  obtain ⟨knocked,_,priceK,_⟩ := Knock132.extended C k served price ad
  obtain ⟨e₀,c₀,ε₀⟩ := appendTest C hc (feedbackCell k) _ served price
  obtain ⟨e₁,c₁,ε₁⟩ := appendTest C hc (feedbackCell k) _ knocked priceK
  refine ⟨e₀.trans ((localTest C k s).1.trans (not_congr e₁).symm), c₀, c₁,
    fun ε => ⟨ε₀ ε, ε₁ ε⟩, ?_, ?_⟩
  · intro z go
    obtain ⟨v,pre,test⟩ := (executes_append step _ _ _ _).mp go
    have eq := (reached83 _ pre).symm.trans (reached83 _ served)
    subst v
    exact taskAfterTest C hr _ (Knock132.ownAtSettlement _) met test
  · intro z go
    obtain ⟨v,pre,test⟩ := (executes_append step _ _ _ _).mp go
    have eq := (reached83 _ pre).symm.trans (reached83 _ knocked)
    subst v
    apply taskAfterTest C hr _ _ (Knock132.taskAt C hr k named83 met) test
    intro i
    have same := APFSib.OriginalReEntry.each_knock_keeps_the_own_cells s.2
    have eq : (after k s).2.1 = s.2.1 := by
      fin_cases k
      · exact same.1
      · exact same.2
    rw [eq]
    exact Knock132.ownAtSettlement _ i

end Seeker.Guard138
