import IndependentPackets
import ScaledService

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFMark.Inside APFOne.OccupiedFlight APFOne.TurnWriter
open APFOne.TicksBeforePair (site)
open APFOne.IndependentInlet APFSib.JointBridge

namespace APFOne.RawWriteScore

/-- The local incident grid norm is the same on all sixteen sign preparations. -/
theorem incident_weight (x : St gTwo) : jweight (LoadedInlet.fly (packet x) site site) = 16 := by
  unfold packet
  rw [(transport _ _).2]
  let a := RelativeRead.outs (firstOf x.2)
  let b := RelativeRead.outs (secondOf x.2)
  change jweight (landed (signZ a.1,signZ a.2) (signZ b.1,signZ b.2)) = 16
  have allCases (u v : Bool × Bool) :
      jweight (landed (signZ u.1,signZ u.2) (signZ v.1,signZ v.2)) = 16 := by
    rcases u with ⟨a,b⟩; rcases v with ⟨c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;>
      norm_num [jweight,weight,landed,TwoWays.jadd,nadd,fromFirst,fromSecond,signZ]
  exact allCases a b

/-- A real-valued function of the raw field left at the writer's own site. -/
noncomputable def score (y : St gTwo) : ℝ :=
  (jweight (y.1.2 site site) : ℝ) / 16

/-- On each successful opposed-pair first write after the common flight, the
raw output field itself contains the calibrated weight of the source. -/
theorem after_actual_writer (x y : St gTwo)
    (write : step gTwo gTwo (writer site) (LoadedInlet.blank x.2 (LoadedInlet.fly (packet x))) y) :
    score y = NativePreparation.equalSum (NativePreparation.original x) := by
  obtain ⟨_,rfl⟩ := write
  have h := local_response x
  unfold fraction at h
  rw [incident_weight] at h
  change (jweight (madePairF site false (LoadedInlet.fly (packet x)) site site) : ℝ) / 16 = _
  simpa only [madePairF, onlyAtJ, true_and, if_true, Int.cast_ofNat] using h

/-- Outside that calibrated source family the absolute score changes under
a common gain while marks, record book, and the complete B01 class agree.
These are exactly the gains of the in-phase and relative-quarter controls. -/
theorem same_physical_class_different_scores (C : NNReal)
    (marks : APFMark.Words.St twoModulators) :
    let x := FirstPairRecord.target site marks
    let a := CornerScalar.state (2,2) x
    let b := CornerScalar.state (0,2) x
    a.2 = b.2 ∧ a.1.1 = b.1.1 ∧
    APFB01.physicalClass (InClass C gTwo) a = APFB01.physicalClass (InClass C gTwo) b ∧
    score a = 1 ∧ score b = 1/2 := by
  dsimp only
  let x := FirstPairRecord.target site marks
  refine ⟨rfl,rfl,(CornerScalar.physical C (2,2) (by decide) x).trans
    (CornerScalar.physical C (0,2) (by decide) x).symm,?_,?_⟩
  all_goals
    change (jweight (CornerScalar.joint _ (onlyAtJ site site TwoWays.singlet site site)) : ℝ) / 16 = _
    norm_num [onlyAtJ,jweight,weight,CornerScalar.joint,CornerScalar.num,TwoWays.cmul,TwoWays.singlet]

end APFOne.RawWriteScore

#print axioms APFOne.RawWriteScore.incident_weight
#print axioms APFOne.RawWriteScore.after_actual_writer
#print axioms APFOne.RawWriteScore.same_physical_class_different_scores
