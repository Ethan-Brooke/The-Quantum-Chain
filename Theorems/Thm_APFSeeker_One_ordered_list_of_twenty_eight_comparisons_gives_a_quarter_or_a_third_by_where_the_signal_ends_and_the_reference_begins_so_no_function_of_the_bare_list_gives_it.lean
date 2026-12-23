/-
name: APFSeeker_One_ordered_list_of_twenty_eight_comparisons_gives_a_quarter_or_a_third_by_where_the_signal_ends_and_the_reference_begins_so_no_function_of_the_bare_list_gives_it
title: One ordered list of twenty eight comparisons gives a quarter or a third by where the signal ends and the reference begins, so no function of the bare list gives it
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 371 (Closet seeker/371), 23 December 2026, 13:47. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. complete, identical, grossTape: the same list, the same launches and the same bill.
 2. twoScores, noUngrouped: two answers.
note: P11 stays counted. Seeker 372 corrects how this is read: the question as typed already keeps its reference count. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TwoCasesWithOneListOfComparisons
import Theorems.Thm_APFSeeker_The_guard_the_paid_futures_and_the_field_give_one_and_the_same_bit_and_with_it_the_ordered_reading_is_the_only_one_that_fits_at_every_precision
import Definitions.Def_APFSeeker_TheComparisonOf370FromAnySourceOfTheBit

set_option autoImplicit false

noncomputable section

namespace Seeker.Link371

open Seeker.Bill367

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt

open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

open Seeker.Bill369

open Seeker.Bill370

open APFOne (gTwo cap)

theorem complete : ∀ i : Rd 2, slots.count i = 1 := by decide

theorem identical :
    (signals pA eA).length = 4 ∧ (anchors pA eA).length = 8 ∧
    (signals pB eB).length = 3 ∧ (anchors pB eB).length = 9 ∧
    (tape pA eA).length = 28 ∧ tape pA eA = tape pB eB :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem grossTape (C : NNReal) (hc : 1 ≤ C) (hr : APFOne.Respects C)
    (ok : 6 ≤ cap C gTwo) :
    let cost := fun l : List Shot => (l.map fun s => Link371.gross C s.1 [] s.2).sum
    cost (tape pA eA) = 624 ∧ cost (tape pB eB) = 624 := by
  have same : tape pA eA = tape pB eB := identical.2.2.2.2.2
  intro cost
  rw [← same,and_self]
  unfold cost
  simp only [gross_eq C hc hr ok]
  decide +kernel

variable (G : Bool → Bool → ℝ) (obs : ∀ x y, G x y = intensity (seat x) (seat y))

include obs

theorem twoScores (δ : NNReal) (hd : 0 < δ) :
    standard G δ axis pA eA = 8 * (δ:ℝ) ∧ standard G δ axis pB eB = 9 * (δ:ℝ) ∧
    scoreOf G δ axis [] pA eA = 1/4 ∧ scoreOf G δ axis [] pB eB = 1/3 := by
  have price (a b : Outs 2) :
      measure G δ a [] b = (δ:ℝ) * (alike b a : ℝ) := by
    rw [measure]
    simp only [obs,bit]
    change (δ:ℝ) * (∑ i : Rd 2, if b i = a i then (1:ℝ) else 0) = _
    rw [alike,← Finset.sum_filter]
    simp
  have u : alike H H = 4 := by decide
  have v : alike J H = 1 := by decide
  have a : (δ:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have aa : standard G δ axis pA eA = 8 * (δ:ℝ) := by
    simp [standard,show pA.2.val = 4 from rfl,show eA.2.val = 2 from rfl,price,
      show alike (oneMatch axis) (high 2) = 1 from v]
    ring
  have bb : standard G δ axis pB eB = 9 * (δ:ℝ) := by
    simp [standard,show pB.2.val = 3 from rfl,show eB.2.val = 3 from rfl,price,
      show alike (oneMatch axis) (high 2) = 1 from v]
    ring
  refine ⟨aa,bb,?_,?_⟩
  · rw [scoreOf,aa]
    simp only [pA,eA,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,price,u,v]
    push_cast
    field_simp
    ring
  · rw [scoreOf,bb]
    simp only [pB,eB,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,price,u,v]
    push_cast
    field_simp
    ring

/-- Even the whole ordered setting list with multiplicities cannot supply the
answer on both trials if there is no information about the grouping. -/
theorem noUngrouped (δ : NNReal) (hd : 0 < δ) {α : Type}
    (trace : List Shot → α) :
    ¬ ∃ f : α → ℝ, ∀ p e, f (trace (tape p e)) = scoreOf G δ axis [] p e := by
  rintro ⟨f,h⟩
  obtain ⟨_,_,u,v⟩ := twoScores G obs δ hd
  have x := h pA eA
  rw [identical.2.2.2.2.2,h pB eB,u,v] at x
  norm_num at x

end Seeker.Link371
