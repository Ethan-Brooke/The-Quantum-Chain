import RepairCapacity

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3 APFMark.Inside LawsOfForm
open APFOne.ServiceMemory APFOne.TurnWriter APFOne.OccupiedFlight APFOne.RepairCapacity
open APFOne.RelativeRead APFOne.PaidRelativeTurn APFOne.QuarterCriterion

namespace APFOne.CutRepair

/-- Both listed sides are driven blank. One optional slot retains a specified
answer; all other cells are set to fixed forms. -/
def disturb (save : Option Expr) : Wire twoModulators.dims :=
  (fun _ => .blank,fun j =>
    if j.val = 0 ∨ j.val = 9 then .cross .blank
    else if j.val = 8 then save.getD .blank else .blank)

theorem drops_both (s : St gTwo) (save : Option Expr) :
    reported (wireState (disturb save) s) = (false,false) := rfl

private theorem lost (x y : St gTwo) (i : Cell) :
    cell (wireState (disturb none) x) i = cell (wireState (disturb none) y) i := by
  cases i with
  | inl j => rfl
  | inr j => fin_cases j <;> rfl

private theorem cut_eq (C : NNReal) (hc : 1 ≤ C) (p : V3) (s : St gTwo)
    (paid : s.1.1 (pairKey p) = true) :
    target C (moved s 0 2) = target C (moved s 0 4) ↔
      ¬ APFPaper5.K1.SideAndRing.held (readsCell (secondOf (moved s 0 2).2)) := by
  classical
  have h := paid_bit_decides_physical_turn C hc p s paid true
  have ne := h.2.2.1.symm.trans h.2.2.2
  exact ⟨fun e hold => (ne.mpr hold) e.symm,fun no => Eq.symm (not_ne_iff.mp (fun k => no (ne.mp k)))⟩

/-- If a disturbance on the original marks leaves the raw grid alone, exact recovery
of the two entering *served* classes requires and suffices to retain one differing
cell in the long case. In the two-step case the targets coincide. -/
theorem matched_cuts (C : NNReal) (hc : 1 ≤ C) (p : V3) (s : St gTwo)
    (paid : s.1.1 (pairKey p) = true) (u v : St gTwo) (ug : u.1 = s.1) (vg : v.1 = s.1) :
    recoverable C p (moved s 0 2) (moved s 0 4) u v ↔
      ¬ APFPaper5.K1.SideAndRing.held (readsCell (secondOf (moved s 0 2).2)) ∨
        ∃ i, cell u i ≠ cell v i :=
  (repair_iff C p (moved s 0 2) (moved s 0 4) u v rfl ug vg paid).trans (or_congr (cut_eq C hc p s paid) Iff.rfl)

/-- Total erasure excludes exact recovery of both long-cycle targets by one original
response. At two steps the target is common and a fixed recovery exists. -/
theorem erase_iff_short (C : NNReal) (hc : 1 ≤ C) (p : V3) (s : St gTwo)
    (paid : s.1.1 (pairKey p) = true) :
    let x := moved s 0 2
    let y := moved s 0 4
    recoverable C p x y (wireState (disturb none) x) (wireState (disturb none) y) ↔
      ¬ APFPaper5.K1.SideAndRing.held (readsCell (secondOf x.2)) := by
  dsimp only
  refine (matched_cuts C hc p s paid (wireState (disturb none) (moved s 0 2)) (wireState (disturb none) (moved s 0 4)) rfl rfl).trans ⟨?_,Or.inl⟩
  rintro (no | ⟨i,ne⟩)
  · exact no
  · exact False.elim (ne (lost _ _ i))

/-- The original K3 answer of either chosen coordinate is enough. The same wire
stores that bit at both cuts and clears both visible sides. One fixed response for
the two specified targets recovers both classes with the original server and bill. -/
theorem keep_one_bit (C : NNReal) (hc : 1 ≤ C) (p : V3) (s : St gTwo)
    (paid : s.1.1 (pairKey p) = true) (high : Bool) :
    let x := moved s 0 2
    let y := moved s 0 4
    let perturb := disturb (some (question high))
    recoverable C p x y (wireState perturb x) (wireState perturb y) := by
  dsimp only
  apply (matched_cuts C hc p s paid (wireState (disturb (some (question high))) (moved s 0 2)) (wireState (disturb (some (question high))) (moved s 0 4)) rfl rfl).mpr
  by_cases h : APFPaper5.K1.SideAndRing.held (readsCell (secondOf (moved s 0 2).2))
  · apply Or.inr
    refine ⟨Sum.inr 8,?_⟩
    have diff : pick high (code (moved s 0 4)) ≠ pick high (code (moved s 0 2)) := by
      cases high
      · exact (detects_basin s).2.mpr h
      · exact (detects_basin s).1.mpr h
    intro e
    apply diff
    exact (question_reads high _).symm.trans (e.symm.trans (question_reads high _))
  · exact Or.inl h

/-- Accounting includes the actual history, disturbance and identical recovery word.
The original final service is the suffix for each branch. -/
theorem whole_bill (p : V3) (n : Nat) (w : Wire twoModulators.dims) (repair : Word Fr gTwo gTwo)
    (bill : resource gTwo ⟨gTwo,repair.append (pKeepTwo p).val.2⟩ = resource gTwo (pKeepTwo p).val) :
    resource gTwo ⟨gTwo,(history n).append (.cons (wired w) (repair.append (pKeepTwo p).val.2))⟩ =
      resource gTwo (pKeepTwo p).val := by
  have base : charge (history n) ⊆ resource gTwo (pKeepTwo p).val := by
    induction n with
    | zero => exact Finset.empty_subset _
    | succ n ih => exact Finset.union_subset (covered p knockSecondWire) ih
  refine (charge_append _ _).trans ?_
  change charge (history n) ∪ (keptFrag gTwo _ _ (wired w) ∪ resource gTwo ⟨gTwo,repair.append (pKeepTwo p).val.2⟩) = _
  rw [bill,Finset.union_eq_right.mpr (covered p w),Finset.union_eq_right.mpr base]

#print axioms matched_cuts
#print axioms erase_iff_short
#print axioms keep_one_bit
#print axioms whole_bill
end APFOne.CutRepair
