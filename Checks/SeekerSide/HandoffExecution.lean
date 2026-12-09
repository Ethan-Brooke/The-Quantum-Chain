import RelativeStageCheck
import ResponseDependence

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFMark.Inside LawsOfForm APFOne.TurnWriter APFOne.RelativeRead
open APFOne.RelativeRecombination
open APFOne.TicksBeforePair (site)

namespace APFOne.HandoffExecution

private def signMarks (turned : Bool) : APFMark.Words.St twoModulators :=
  (fun _ => LawsOfForm.Form.blank, fun j =>
    if j.val = 0 ∨ j.val = 9 ∨ (turned = true ∧ j.val = 13)
    then LawsOfForm.marked else LawsOfForm.Form.blank)

private def signStart (turned : Bool) : St gTwo :=
  FirstPairRecord.start site false (signMarks turned)

/-- Builder pass 215's own integer number for the two modulators. -/
def sourceNumber (s : St gTwo) : Num4 := numOfTwo (firstOf s.2) (secondOf s.2)

theorem source_numbers :
    sourceNumber (signStart false) = (⟨1,1,1,1⟩ : Num4) ∧
    sourceNumber (signStart true) = (⟨1,1,-1,1⟩ : Num4) := ⟨rfl,rfl⟩

/-- Pass 218's alignment hypothesis already fails at every pair of grid sites
on each of the original blank-record controls, including the writer site. -/
theorem original_start_unaligned (turned : Bool) (p q : V3) :
    ¬ Agree gTwo.1 p q (signStart turned) := by
  intro h
  have coordinate := congrArg Num4.x h
  change (onlyAtJ site site (FirstPairRecord.rawJoint false) p q).1.x =
    (sourceNumber (signStart turned)).x at coordinate
  cases turned <;> simp [source_numbers, onlyAtJ, FirstPairRecord.rawJoint, TwoWays.pairOf,
    TwoWays.cmul] at coordinate <;> split at coordinate <;> norm_num [zeroJ] at coordinate

/-- No common successful joined word can deliver both original modulator
numbers into its grid. This permits any fixed extraction of the whole grid,
including a cell address determined by that grid, and any terminal context. -/
theorem no_common_grid_handoff {h : Ctx} (w : Word Fr gTwo h)
    (decode : TiedGrid.St → Num4) :
    ¬ ∃ ends : Bool → St h, ∀ b,
      Executes step w (signStart b) (ends b) ∧ decode (ends b).1 = sourceNumber (signStart b) := by
  rintro ⟨ends, runsOn⟩
  have same := ResponseDependence.same_grid_after_response w
    (show (signStart false).1 = (signStart true).1 from rfl) (runsOn false).1 (runsOn true).1
  have eq := (runsOn false).2.symm.trans ((congrArg decode same).trans (runsOn true).2)
  rw [source_numbers.1,source_numbers.2] at eq
  have bad := congrArg Num4.y eq
  norm_num at bad

/-- The proposed corner placement is the grid's installed pair constructor
with a fixed reference and the recovered number on the other input. -/
theorem prepared_pair_at (p q : V3) (s : St gTwo) :
    pairF (MarkGrid.onlyAt p ⟨1,0,0,0⟩) (MarkGrid.onlyAt q (sourceNumber s)) p q =
      (sourceNumber s, ⟨0,0,0,0⟩) := by
  generalize sourceNumber s = n
  cases n
  simp [pairF,MarkGrid.onlyAt,TwoWays.pairOf,TwoWays.cmul]

/-- Directly installing the coherent one-row joint as the original grid input
also changes what the opposed-pair writer can form at the named site. -/
theorem bare_filter_on_encoded_row (n : Num4) :
    gainPair false (n, ⟨0,0,0,0⟩) ≠ TwoWays.singlet := by
  intro e
  have r := congrArg (fun j : TwoWays.Joint2 => j.2.r) e
  norm_num [gainPair,TwoWays.singlet] at r

/-- A physical relative report in the wider continuation supplies an exact
statistic for the equal-sum effect. A calibrated statistic is not a sampled
measurement outcome. The report's membership and bill are in OtherTaskProbe. -/
noncomputable def weightFromBits (v : Outputs) : ℝ := (2 + sign v.1 + sign v.2) / 4

theorem reported_weight_on_all_inputs (s : St gTwo) :
    weightFromBits (reported (report s)) = Sib263Comparison.equalSumWeight (represented s) := by
  rw [reads_relative]
  have e := (codes_cross s).1
  unfold weightFromBits
  rw [show 2 + sign (code s).1 + sign (code s).2 = 2 + APFPaper5.K3.crossRe (represented s) by linarith]
  let a := outs (firstOf s.2)
  let b := outs (secondOf s.2)
  change (2 + (signOf a.1 * signOf b.1 + signOf a.2 * signOf b.2)) / 4 =
    ((signOf a.1 + signOf b.1)^2 + (signOf a.2 + signOf b.2)^2) / 8
  have allSigns (u v : Outputs) :
      (2 + (signOf u.1 * signOf v.1 + signOf u.2 * signOf v.2)) / 4 =
      ((signOf u.1 + signOf v.1)^2 + (signOf u.2 + signOf v.2)^2) / 8 := by
    rcases u with ⟨a,b⟩
    rcases v with ⟨c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> norm_num [signOf]
  exact allSigns a b

end APFOne.HandoffExecution

#print axioms APFOne.HandoffExecution.source_numbers
#print axioms APFOne.HandoffExecution.original_start_unaligned
#print axioms APFOne.HandoffExecution.no_common_grid_handoff
#print axioms APFOne.HandoffExecution.prepared_pair_at
#print axioms APFOne.HandoffExecution.bare_filter_on_encoded_row
#print axioms APFOne.HandoffExecution.reported_weight_on_all_inputs
