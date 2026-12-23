/-
name: APFVoid_on_097_one_fixed_comparison_writes_whether_a_preparation_is_the_one_asked_for_and_either_answer_can_be_shown_and_paid_and_the_task_is_still_served
title: On 097 one fixed comparison writes whether a preparation is the one asked for, and either answer can be shown and paid, and the task is still served
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the working record of the occupant, saturation and K1 studies of 20 and 21 December 2026, Closet void/occupant-foundation-history, filed on main 23 December (message 033); research, carried under record 196.
 Definitions are placed apart from theorems, and "private" is dropped where that needs it. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. comparison: for each target there is one wire that marks "the same" on one place and "not the same" on another, on every preparation, at no charge.
 2. reveal: a marked place can be read on the spent history and leaves the room as it is.
 3. paid_score, score_respects_both_classes: so the score one or nought is the answer of a paid run, and goes by the classes on both sides.
note: It is the score of sameness only. It is not K1's score. The room is the original one of 097 or 316, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheScoreOfSamenessReadFromAMarkedPlace

set_option autoImplicit false

namespace Astra.Terminal097

open APFOne APFPaper1.Continuation APFOne.OccupiedFlight APFOne.TurnWriter

open APFMark.Inside (Wire twoModulators)

open Seeker

open Seeker.RingTest (D)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open Seeker.Return304

open Seeker.Persistence307 (paid budget finish)

open Seeker.Original097 (joint97)

open Seeker.Five097 (packed97 bits97 raw97)

open Seeker.Derivation (flatFinish flatWrite)

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

/-- These are exactly the three varying bits of the original reached finish. -/
private theorem pins_eq_iff (x y u v : D) :
    (∀ j ∈ pins, bits (finish x y) j = bits (finish u v) j) ↔
      joint97 x y = joint97 u v := by
  constructor
  · intro h
    have same (j : Fin 18) (hj : j ∈ pins) :
        LawsOfForm.value ((packed97 x y).2 j) = LawsOfForm.value ((packed97 u v).2 j) := by
      have e := h j hj
      simpa only [bits, finish, Service097.off97] using e
    have code := (Five097.packedBits97 x y).symm.trans
      ((congrArg₂ Prod.mk (same 4 (by decide)) (congrArg₂ Prod.mk
        (same 13 (by decide)) (same 17 (by decide)))).trans (Five097.packedBits97 u v))
    exact (Five097.packedClass97 x y u v).mp (congrArg raw97 code)
  · intro h j _
    exact congrArg (fun r => bits r j) ((Original097.boundary97 x y u v).2.mpr h)

/-- One fixed comparator per target. It sets an interior bit for match and one
for mismatch. The preparation and comparison complete in either case. -/
theorem comparison (u v : D) :
    ∃ wire : Wire twoModulators.dims, charge (instruction wire) = ∅ ∧
      ∀ (C : NNReal) (hc : 1 ≤ C) (b : Bool) (m : Memory) (x y : D),
        let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
        let w := (Chain097.history97 x y).append (instruction wire)
        let z := push wire (finish x y)
        paid C hr (start site b m) w z ∧
          (bits z 0 = true ↔ joint97 x y = joint97 u v) ∧
          (bits z 1 = true ↔ joint97 x y ≠ joint97 u v) ∧
          (∀ j, j ≠ 0 → j ≠ 1 → bits z j = bits (finish x y) j) := by
  obtain ⟨expr, check⟩ := matchBits (bits (finish u v)) pins
  let cells (j : Fin 18) : LawsOfForm.Expr :=
    if j = 0 then expr else if j = 1 then .cross expr else pinBit j
  refine ⟨guarded cells, emptyKeys cells, ?_⟩
  intro C hc b m x y hr w z
  let r := finish x y
  have lit : litAt r :=
    APFSib.OriginalReEntry.the_original_word_draws_both_cells (flatWrite (packed97 x y)).2
  have table := tableOn cells r lit
  have result (j : Fin 18) : bits z j = readExpr r (cells j) := congrFun table j
  have hit : readExpr r expr = true ↔ joint97 x y = joint97 u v :=
    (check r).trans (pins_eq_iff x y u v)
  have run := runOne (guarded cells) r
  obtain ⟨_, _, before, _, met, cost, _⟩ := Chain097.physical97 C hc hr b m x y
  have kept : charge (instruction (guarded cells)) = ∅ := emptyKeys cells
  have after : paid C hr (start site b m) w z := by
    apply budget hc hr ((executes_append step _ _ _ _).2 ⟨r,before,run⟩)
    · intro t ht
      have ok := met t ht
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp ht
      change j.val z = true
      rw [a_closed_word_that_keeps_no_record_changes_no_distinction_of_the_one_world
        gTwo (instruction (guarded cells)) r z kept run j.val j.property]
      exact ok
    · rw [charge_append, cost, kept, Finset.union_empty]
  refine ⟨after, ?_, ?_, ?_⟩
  · simpa only [result 0, cells, if_pos rfl] using hit
  · rw [result]
    change (!readExpr r expr) = true ↔ joint97 x y ≠ joint97 u v
    have negated (a : Bool) : (!a) = true ↔ ¬ a = true := by cases a <;> decide
    exact (negated _).trans (not_congr hit)
  · intro j h0 h1
    rw [result]
    simp only [cells, if_neg h0, if_neg h1, atPin]
    rfl

/-- Reveal the chosen interior outcome on the actual spent prefix. A true bit
admits the read and the whole word ends in the same served room. -/
theorem reveal {C : NNReal} (hc : 1 ≤ C) {hr : Respects C} {s z : Room}
    {w : Seeker.Trial150.LocalWord} (p : paid C hr s w z) (j : Fin 18) :
    let read := Cells151.readCell (.inr j)
    (InClass C gTwo s ⟨gTwo,w.append read⟩ ↔ bits z j = true) ∧
      (bits z j = true → paid C hr s (w.append read) z) := by
  intro read
  have cost : charge (w.append read) = keys := by
    rw [charge_append, p.2.2.2.1, Finset.union_eq_left.mpr (Cells151.cost (.inr j))]
  have yes (h : bits z j = true) : paid C hr s (w.append read) z := by
    have tail := (Cells151.readIff (.inr j) z z).mpr ⟨h,rfl⟩
    exact budget hc hr ((executes_append step _ _ _ _).2 ⟨z,p.1,tail⟩) p.2.2.1 cost
  refine ⟨⟨?_, fun h => (yes h).2.1⟩, yes⟩
  intro fits
  obtain ⟨⟨t, ran⟩, _⟩ := (p.2.2.2.2.2 read).mp fits
  exact ((Cells151.readIff (.inr j) z t).mp ran).1

/-- Paid realization of the equality score. The two positive reveals name
separate words. The same computation precedes either reveal. -/
theorem paid_score (u v : D) :
    ∃ wire : Wire twoModulators.dims, charge (instruction wire) = ∅ ∧
      ∀ (C : NNReal) (hc : 1 ≤ C) (b : Bool) (m : Memory) (x y : D),
        let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
        let w := (Chain097.history97 x y).append (instruction wire)
        let z := push wire (finish x y)
        paid C hr (start site b m) w z ∧ reportedValue z = classScore x y u v ∧
          (joint97 x y = joint97 u v →
            paid C hr (start site b m) (w.append (Cells151.readCell (.inr 0))) z) ∧
          (joint97 x y ≠ joint97 u v →
            paid C hr (start site b m) (w.append (Cells151.readCell (.inr 1))) z) := by
  obtain ⟨wire, fee, run⟩ := comparison u v
  refine ⟨wire, fee, ?_⟩
  intro C hc b m x y hr w z
  obtain ⟨done, yes, no, _⟩ := run C hc b m x y
  have observed : bits z 0 = true ↔ joint97 x y = joint97 u v := yes
  refine ⟨done, ?_, fun h => (reveal hc done 0).2 (yes.mpr h),
    fun h => (reveal hc done 1).2 (no.mpr h)⟩
  classical
  simp only [reportedValue, classScore, observed]

theorem score_respects_both_classes {x y x' y' u v u' v' : D}
    (hp : joint97 x y = joint97 x' y') (ht : joint97 u v = joint97 u' v') :
    classScore x y u v = classScore x' y' u' v' := by
  classical
  simp only [classScore, hp, ht]

end Astra.Terminal097
