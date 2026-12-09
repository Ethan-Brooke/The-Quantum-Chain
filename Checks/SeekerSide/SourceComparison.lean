import CommonSourceRun
import GaussianBypass
import TaggedReturn
import ServedTransfer

set_option autoImplicit false
noncomputable section
open Matrix APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFSib.Place APFSib.CZResource APFSib.ResWorld APFSib.MTree APFSib.WorldInst APFSib.WorldJoin
open APFOne.TurnWriter APFOne.OccupiedFlight APFOne.RegisterTransfer APFOne.CodedReceiver
open APFOne.TicksBeforePair (site)
open APFOne.GaussianBypass (beta encodeG orient adjustment)
namespace APFOne.SourceComparison

def sampleAt (n : Fin 4) (z : St gTwo) : Vector :=
  encodeG (toC (TwistedExchange.atPort z))
    (toC (CommonSourceRun.facing n (z.1.2 (CommonSourceRun.wing n) site))) (toC (z.1.2 site site))

def required (r : Bool) (n : Fin 4) : Vector :=
  encodeG (toC zeroJ) (toC (DonorCalibration.packet n)) (toC (SpatialReceiver.signal r))

private theorem gain_four (j : TwoWays.Joint2) :
    toC (CornerScalar.joint (4,0) j) = (4 : ℂ) • toC j := by
  funext ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    simp [toC,cpart,CornerScalar.joint,CornerScalar.num,TwoWays.cmul,Complex.mul_re,Complex.mul_im]

/-- The data come from three literal addresses of one served field.
    This is a sampling equation; it assigns no execution or price to sampling. -/
theorem from_one_field (a : Bool) (n : Fin 4) :
    sampleAt n (CommonSourceRun.after false a) = (4 : ℂ) • required false n := by
  obtain ⟨s,v,d⟩ := CommonSourceRun.actual_packets a n
  change encodeG (toC ((CommonSourceRun.after false a).1.2 SpatialReceiver.port site)) _ _ = _
  rw [v,d,s,gain_four,gain_four,required,← GaussianBypass.equivariant]
  have z : toC zeroJ = (4 : ℂ) • toC zeroJ := by
    funext ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> norm_num [toC,cpart,zeroJ]
  exact congrArg (fun x => encodeG x _ _) z

theorem signal_ratio : toC (SpatialReceiver.signal true) = beta • toC (SpatialReceiver.signal false) := by
  funext ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    norm_num [beta,toC,cpart,SpatialReceiver.signal,LoadedResult.scale,TwoWays.singlet,
      CornerScalar.joint,CornerScalar.num,TwoWays.cmul,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im]

theorem orientation_commutes (k g : ℂ) (v : Vector) :
    orient k (g • v) = g • orient k v := by
  funext w
  by_cases e : w.1.2 = 0 <;> simp [orient,e,smul_eq_mul]
  ring

theorem target_setting (n : Fin 4) : orient beta (required false n) = required true n := by
  unfold required encodeG
  rw [GaussianBypass.orient_code,signal_ratio,smul_comm beta adjustment]

/-- Sampling the physical unturned preparation and applying a fixed selector
    yields exactly the turned-route target, at the same overall gain. -/
theorem both_routes (r a : Bool) (n : Fin 4) :
    (if r then orient beta (sampleAt n (CommonSourceRun.after false a))
     else sampleAt n (CommonSourceRun.after false a)) = (4 : ℂ) • required r n := by
  cases r <;> simp [from_one_field,orientation_commutes,target_setting]

theorem owner_data (r a b : Bool) (n : Fin 4) :
    required r n = orient adjustment (represented (ServedTransfer.trial r a b n)) := by
  rw [represented,GaussianBypass.orient_code]
  have s : (GridFollower.terminal r a).1.2 site site = SpatialReceiver.signal r := by
    rw [SpatialReceiver.actual_signal]; rfl
  have v : TwistedExchange.atPort (GridFollower.terminal r a) = zeroJ :=
    (SpatialReceiver.only_reference_changes r a).2.1
  have d : TwistedExchange.atPort (DonorCalibration.calibrated b n) = DonorCalibration.packet n :=
    DonorCalibration.port_value b n
  unfold ServedTransfer.trial
  dsimp only
  rw [s,v,d]
  rfl

private theorem branch_orientation (tag : TaggedReturn.Tag) (l r s : Corners) :
    orient adjustment⁻¹ (branch (TaggedReturn.index tag) (encodeG l r s)) =
      branch (TaggedReturn.index tag) (encode l r s) := by
  cases tag
  · change orient adjustment⁻¹ (branch 25 (encode l r (adjustment • s))) = _
    rw [branch25,orientation_commutes,GaussianBypass.orient_code,smul_smul,
      show adjustment⁻¹ * adjustment = 1 from by
        apply inv_mul_cancel₀; intro e; have h := GaussianBypass.adjustment_unit; rw [e] at h; norm_num at h,
      one_smul,TaggedReturn.index,branch25]
  · change orient adjustment⁻¹ (branch 19 (encode l r (adjustment • s))) = _
    rw [branch19,orientation_commutes,GaussianBypass.orient_code,smul_smul,
      show adjustment⁻¹ * adjustment = 1 from by
        apply inv_mul_cancel₀; intro e; have h := GaussianBypass.adjustment_unit; rw [e] at h; norm_num at h,
      one_smul,TaggedReturn.index,branch19]

/-- Same tagged leaf, exact original owner data for every donor phase and
    route, with a retained shell. The return is an exact inverse on data. -/
theorem return_original (tag : TaggedReturn.Tag) (σ : Fin 4 → Sit) (atOrigin : σ 0 = start)
    (r a b : Bool) (n : Fin 4) :
    let x := ServedTransfer.trial r a b n
    TaggedReturn.restore tag (TaggedReturn.shell x)
      (orient adjustment⁻¹ (leafKM (oneStep σ) (branchLeaf σ (TaggedReturn.index tag)) *ᵥ required r n))
      = some (TaggedReturn.effect tag x) := by
  dsimp only
  rw [owner_data r a b n,(native_leaf σ _).1,atOrigin,represented,GaussianBypass.orient_code]
  exact (congrArg (TaggedReturn.restore tag _) (branch_orientation tag _ _ _)).trans
    (TaggedReturn.exact_return tag _)

end APFOne.SourceComparison
#print axioms APFOne.SourceComparison.from_one_field
#print axioms APFOne.SourceComparison.signal_ratio
#print axioms APFOne.SourceComparison.both_routes
#print axioms APFOne.SourceComparison.return_original
