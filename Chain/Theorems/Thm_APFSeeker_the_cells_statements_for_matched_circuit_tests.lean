/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 151
name: APFSeeker_the_cells_statements_for_matched_circuit_tests
title: Cells in the matched circuit tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 151, Cells151.lean and its original source and build records.
statement: Each cell is individually available on a paid, completed original service. A successful direct observation has the same complete room and carries no extra key.
-/
import Definitions.Def_APFSeeker_TheCellsForMatchedCircuitTests

set_option autoImplicit false

open APFPaper1.Continuation APFOne APFOne.OccupiedFlight LawsOfForm

open Seeker.Dispatch (Room keys)

open Seeker.Trial150 (LocalWord Complete launch)

namespace Seeker.Cells151

theorem fromPrefix (C : NNReal) (x s : Room) (w : LocalWord)
    (run : Executes step w x s) (paid : charge w = keys) :
    (fun u : WordFrom Fr gTwo => InClass C gTwo x ⟨u.1,w.append u.2⟩) = residual C s := by
  funext u
  apply propext
  rw [Close124.fitsAfter C w run,paid]
  rfl

theorem readIff (a : Cell) (s t : Room) :
    Executes step (readCell a) s t ↔ bit s a = true ∧ t = s := by
  cases a with
  | inr j => exact Tap150.runIff j s t
  | inl i =>
    constructor
    · rintro ⟨q,⟨yes,eq⟩,ht⟩
      change q = s at eq
      change q = t at ht
      exact ⟨yes,ht.symm.trans eq⟩
    · rintro ⟨yes,eq⟩
      subst t
      exact ⟨s,⟨yes,rfl⟩,rfl⟩

theorem cost (a : Cell) : charge (readCell a) ⊆ keys := by
  cases a with
  | inr j => exact Tap150.cost j
  | inl i =>
    change (Finset.map (inrE gTwo) ∅ ∪ ∅) ⊆ keys
    rw [Finset.map_empty,Finset.union_empty]
    exact Finset.empty_subset _

theorem readResidual (C : NNReal) (s : Room) (fit : calibration gTwo keys ≤ cap C gTwo)
    (a : Cell) : residual C s ⟨gTwo,readCell a⟩ ↔ bit s a = true := by
  constructor
  · rintro ⟨⟨z,run⟩,_⟩
    exact ((readIff a s z).1 run).1
  · intro yes
    refine ⟨⟨s,(readIff a s s).2 ⟨yes,rfl⟩⟩,?_⟩
    change calibration gTwo (keys ∪ charge (readCell a)) ≤ cap C gTwo
    rwa [Finset.union_eq_left.mpr (cost a)]

theorem cellAgreement (C : NNReal) (s t : Room) (fit : calibration gTwo keys ≤ cap C gTwo)
    (eq : residual C s = residual C t) (a : Cell) : bit s a = bit t a :=
  Bool.eq_iff_iff.mpr <| (readResidual C s fit a).symm.trans <|
    (iff_of_eq (congrFun eq ⟨gTwo,readCell a⟩)).trans (readResidual C t fit a)

theorem allValues (C : NNReal) (s t : Room) (fit : calibration gTwo keys ≤ cap C gTwo)
    (eq : residual C s = residual C t) :
    (∀ i : Fin 2, value (s.2.1 i) = value (t.2.1 i)) ∧
      ∀ j : Fin 18, value (s.2.2 j) = value (t.2.2 j) :=
  ⟨fun i => cellAgreement C s t fit eq (.inl i), fun j => cellAgreement C s t fit eq (.inr j)⟩

theorem residualIff (C : NNReal) (s : Room) (u : WordFrom Fr gTwo) :
    residual C s u ↔ InClass C gTwo s u ∧ calibration gTwo (keys ∪ charge u.2) ≤ cap C gTwo := by
  constructor
  · rintro ⟨run,bill⟩
    have sub : charge u.2 ⊆ keys ∪ charge u.2 := Finset.subset_union_right
    have price : calibration gTwo (charge u.2) ≤ calibration gTwo (keys ∪ charge u.2) :=
      Nat.cast_le.mpr (Finset.card_le_card sub)
    exact ⟨⟨run,le_trans price bill⟩,bill⟩
  · rintro ⟨⟨run,_⟩,bill⟩
    exact ⟨run,bill⟩

theorem sameGrid (C : NNReal) (s t : Room) (grid : s.1 = t.1)
    (fit : calibration gTwo keys ≤ cap C gTwo) :
    residual C s = residual C t ↔
      (∀ i : Fin 2, value (s.2.1 i) = value (t.2.1 i)) ∧
      ∀ j : Fin 18, value (s.2.2 j) = value (t.2.2 j) := by
  refine ⟨allValues C s t fit,?_⟩
  intro mark
  have eq := ReturnTest.agree_gives_same_profile C s t ⟨grid,mark⟩
  funext u
  apply propext
  rw [residualIff,residualIff,eq]

/-- Each cell is individually available on a paid, completed original service.
A successful direct observation has the same complete room and carries no extra key. -/
theorem completeRead (C : NNReal) (hr : Respects C) (b : Bool) (w : LocalWord)
    (s : Room) (h : Complete C hr b w s) (a : Cell) :
    (InClass C gTwo (launch b) ⟨gTwo,w.append (readCell a)⟩ ↔ bit s a = true) ∧
    (bit s a = true → Complete C hr b (w.append (readCell a)) s) ∧
    charge (w.append (readCell a)) = keys := by
  have pay := h.2.1.2
  change calibration gTwo (charge w) ≤ cap C gTwo at pay
  rw [h.2.2.2.1] at pay
  have eq := fromPrefix C _ _ w h.1 h.2.2.2.1
  refine ⟨(iff_of_eq (congrFun eq ⟨gTwo,readCell a⟩)).trans (readResidual C s pay a),?_,?_⟩
  · intro yes
    exact Result150.appendIdentityRead C hr b w _ s h ((readIff a s s).2 ⟨yes,rfl⟩) (cost a)
  · rw [charge_append,h.2.2.2.1,Finset.union_eq_left.mpr (cost a)]

end Seeker.Cells151
