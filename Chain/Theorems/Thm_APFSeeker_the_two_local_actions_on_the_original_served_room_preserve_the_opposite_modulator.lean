/-
APF research tree candidate, 2026-12-11
name: APFSeeker_the_two_local_actions_on_the_original_served_room_preserve_the_opposite_modulator
title: Either local wire changes its own modulator while preserving the opposite complete modulator
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, trial 123 single-cell native wire and trial 128 original served finish on either launch side.
statement: Each selected native wire changes its own cell and keeps the full opposite modulator, field and book. Both orders give the same room. Each complete named trial serves the full task and costs four addresses, subject to actual execution and the spent-prefix resource union for later words.
-/
import Definitions.Def_APFSeeker_TheTwoLocalMarkActionsOnTheOriginalServedRoom
import Theorems.Thm_APFSeeker_the_original_serving_word_keeps_the_same_input_K4_corner_at_weight_one_hundred_twenty_eight_for_four_addresses

set_option autoImplicit false
open LawsOfForm APFPaper1.Continuation APFPaper6 APFOne APFOne.TurnWriter
open APFMark.Inside (twoModulators modulator firstOf secondOf Wire runWire drawCell)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord)
open Seeker.Return (satisfies)
open Seeker.Match128

namespace Seeker.Local130

theorem runLocal (right : Bool) (s : Room) :
    Executes step (localWord right) s (afterLocal right s) := by
  have same : runWire twoModulators.dims (wire right) s.2 = (afterLocal right s).2 := by
    apply Prod.ext
    · exact funext (APFMark.Inside.a_listed_cell_drawn_is_that_cell _ s.2)
    · funext j
      change drawCell _ _ (if j.val = cell right then Expr.cross _ else _) =
        if j.val = cell right then Form.cross (s.2.2 j) else s.2.2 j
      split
      · exact congrArg Form.cross (APFMark.Inside.a_cell_off_the_list_drawn_is_that_cell _ s.2 j)
      · exact APFMark.Inside.a_cell_off_the_list_drawn_is_that_cell _ s.2 j
  exact ⟨afterLocal right s,⟨trivial,Prod.ext rfl same.symm⟩,rfl⟩

theorem localCost (right : Bool) : charge (localWord right) ⊆ keys := by
  change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators (wire right))) ∪ ∅ ⊆ keys
  simpa only [Finset.union_empty] using Seeker.Dispatch.wireCost (wire right)

/-- Each complete ten-cell factor has the literal claimed state; the book and field stay fixed. -/
theorem localFactors (s : Room) :
    firstOf (afterLocal false s).2 = ownAction (firstOf s.2) ∧
    secondOf (afterLocal false s).2 = secondOf s.2 ∧
    firstOf (afterLocal true s).2 = firstOf s.2 ∧
    secondOf (afterLocal true s).2 = ownAction (secondOf s.2) ∧
    (∀ r, (afterLocal r s).1 = s.1) := by
  refine ⟨?_,?_,?_,?_,fun _ => rfl⟩ <;>
    apply Prod.ext <;> first | rfl | (funext j; fin_cases j <;> rfl)

theorem genuine (m : APFMark.Inside.St modulator) :
    value ((ownAction m).2 2) = !(value (m.2 2)) ∧ ownAction m ≠ m := by
  refine ⟨rfl,?_⟩
  intro h
  have e := congrArg (fun a : APFMark.Inside.St modulator => value (a.2 2)) h
  change (!(value (m.2 2))) = value (m.2 2) at e
  cases hv : value (m.2 2) <;> simp [hv] at e

theorem commute (s : Room) :
    afterLocal true (afterLocal false s) = afterLocal false (afterLocal true s) := by
  apply Prod.ext
  · rfl
  apply Prod.ext
  · rfl
  funext j
  change Fin 18 at j
  fin_cases j <;> rfl

theorem keepTask (C : NNReal) (hr : Respects C) (s : Room) (met : satisfies C hr s)
    (right : Bool) : satisfies C hr (afterLocal right s) := by
  intro t ht
  have ok := met t ht
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
  change d.val s = true at ok
  change d.val (afterLocal right s) = true
  rcases Finset.mem_insert.mp hd with eq | inside
  · subst d
    exact ok
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp inside
    change Fin 2 at i
    fin_cases i <;> cases right <;> exact ok

theorem bothOrders (s : Room) (r : Bool) :
    Executes step (inOrder r) s (finishInOrder r s) ∧
    finishInOrder r s = finishInOrder (!r) s ∧ charge (inOrder r) ⊆ keys := by
  refine ⟨(executes_append step _ _ _ _).2 ⟨_,runLocal r s,runLocal (!r) _⟩,?_,?_⟩
  · cases r
    · exact commute s
    · exact (commute s).symm
  · rw [inOrder,charge_append]
    exact Finset.union_subset (localCost r) (localCost (!r))

/-- The original admitted service supplies the reached start of both possible orders. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b r : Bool) :
    let x := FirstPairRecord.start site b named83
    let y := prepared b named83
    let z := finished b named83
    let p := word.append (inOrder r)
    let f := finishInOrder r z
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    Executes step preword x y ∧ Executes step sameWord.val.2 y z ∧ InClass C gTwo y sameWord.val ∧
    WriterBoundary.ServesAt C hr (atPair b named83) (written b named83) ∧
    satisfies C hr z ∧ Executes step word x z ∧ Executes step p x f ∧
    satisfies C hr (afterLocal r z) ∧ satisfies C hr f ∧ f.1 = z.1 ∧
    charge sameWord.val.2 = keys ∧ charge p = insert key keys ∧
    (∀ ε, Price086.bill86 ε p = 4*ε) ∧ (InClass C gTwo x ⟨gTwo,p⟩ ↔ 4 ≤ cap C gTwo) ∧
    ∀ {t : Ctx} (u : Word Fr gTwo t), InClass C gTwo x ⟨t,p.append u⟩ ↔
      (∃ v, Executes step u f v) ∧ calibration gTwo (insert key keys ∪ charge u) ≤ cap C gTwo := by
  intro x y z p f
  obtain ⟨owner,member,prerun,serve,ad,full,task,history,three,four,_,_,_⟩ :=
    Run128.served C hc hr b named83 (firstOpen128 b named83) (pairOpen128 b named83)
  have endRun : Executes step p x f :=
    (executes_append step _ _ _ _).2 ⟨z,history,(bothOrders z r).1⟩
  have spent : charge p = insert key keys := by
    change charge (word.append (inOrder r)) = _
    rw [charge_append,four,Finset.union_eq_left.mpr
      ((bothOrders z r).2.2.trans (Finset.subset_insert _ _))]
  have size : calibration gTwo (charge p) = 4 := by
    rw [spent,← four]
    exact Run128.sizeAll
  have task' := keepTask C hr z task r
  refine ⟨owner,member,prerun,serve,ad,full,task,history,endRun,task',
    keepTask C hr _ task' (!r),rfl,three,spent,?_,?_,?_⟩
  · intro ε
    change ε * calibration gTwo (charge p) = 4*ε
    rw [size,mul_comm]
  · change ((_ ∧ calibration gTwo (charge p) ≤ _) ↔ _)
    rw [size]
    exact and_iff_right ⟨f,endRun⟩
  · intro t u
    simpa only [spent] using Close124.fitsAfter C p endRun u

/-- Either individual action can be the next admitted word, charged on the actual prefix. -/
theorem eachAlone (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b r : Bool) :
    let x := FirstPairRecord.start site b named83
    let z := finished b named83
    let p := word.append (localWord r)
    let f := afterLocal r z
    Executes step p x f ∧ satisfies C hr f ∧
    Corner126.score (f.1.2 site site) true (TubeJoint.ctxSideAt site 2) = 128 ∧
    charge p = insert key keys ∧ (∀ ε, Price086.bill86 ε p = 4*ε) ∧
    (InClass C gTwo x ⟨gTwo,p⟩ ↔ 4 ≤ cap C gTwo) ∧
    ∀ {t : Ctx} (u : Word Fr gTwo t), InClass C gTwo x ⟨t,p.append u⟩ ↔
      (∃ v, Executes step u f v) ∧ calibration gTwo (insert key keys ∪ charge u) ≤ cap C gTwo := by
  intro x z p f
  obtain ⟨_,_,_,_,_,_,task,history,_,four,_,_,_⟩ :=
    Run128.served C hc hr b named83 (firstOpen128 b named83) (pairOpen128 b named83)
  have endRun : Executes step p x f := (executes_append step _ _ _ _).2 ⟨z,history,runLocal r z⟩
  have spent : charge p = insert key keys := by
    change charge (word.append (localWord r)) = _
    rw [charge_append,four,Finset.union_eq_left.mpr ((localCost r).trans (Finset.subset_insert _ _))]
  have size : calibration gTwo (charge p) = 4 := by
    rw [spent,← four]
    exact Run128.sizeAll
  refine ⟨endRun,keepTask C hr z task r,homeScore128 b named83,spent,?_,?_,?_⟩
  · intro ε
    change ε * calibration gTwo (charge p) = 4*ε
    rw [size,mul_comm]
  · change ((_ ∧ calibration gTwo (charge p) ≤ _) ↔ _)
    rw [size]
    exact and_iff_right ⟨f,endRun⟩
  · intro t u
    simpa only [spent] using Close124.fitsAfter C p endRun u

end Seeker.Local130
