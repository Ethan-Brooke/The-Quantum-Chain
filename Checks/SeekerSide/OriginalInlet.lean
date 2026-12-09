import PrewriteReference
import SourceComparison

set_option autoImplicit false
noncomputable section
open Matrix APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid APFSib.Place APFSib.MTree APFSib.WorldInst APFSib.WorldJoin
open APFOne.TurnWriter APFOne.OccupiedFlight APFOne.CodedReceiver APFOne.RegisterTransfer
open APFOne.TicksBeforePair (site)
namespace APFOne.OriginalInlet
abbrev Amp := PrewriteReference.Amp

/-- A single chart of the joint immediately before the original first writer.
    Its only setting is the donor orientation. The route label is absent. -/
def chart (n : Fin 4) (j : TwoWays.Joint2) : Vector :=
  GaussianBypass.encodeG (toC zeroJ)
    (toC (CornerScalar.joint (DonorCalibration.gain n) (PrewriteReference.localRef j)))
    (toC (gainPair false j))

def row (a b : Amp) := IndependentInlet.landed a b

theorem input_law (n : Fin 4) (a b : Amp) :
    chart n (row a b) =
      GaussianBypass.encodeG (toC zeroJ)
        (toC (CornerScalar.joint (DonorCalibration.gain n) (PrewriteReference.formatRef (2*a.1,2*a.2))))
        (toC (CornerScalar.joint (a.1+b.1,a.2+b.2) TwoWays.singlet)) := by
  unfold chart row PrewriteReference.localRef
  rw [(PrewriteReference.split_local a b).1,(PrewriteReference.split_local a b).2]

private theorem uncast {j k : TwoWays.Joint2} (e : toC j = toC k) : j = k := by
  have h := congrArg TaggedReturn.integerJoint e
  simpa only [TaggedReturn.integral_inverse] using h

/-- At fixed orientation the full coded vector determines both incoming
    complex Gaussian amplitudes, including the sign of their relative phase. -/
theorem faithful (n : Fin 4) (a b c d : Amp) (h : chart n (row a b) = chart n (row c d)) :
    a = c ∧ b = d := by
  rw [input_law,input_law] at h
  obtain ⟨_,hd,hs⟩ := (GaussianBypass.equal_data _ _ _ _ _ _).mp h
  have h1 := congrArg (fun j : TwoWays.Joint2 => j.1.r) (uncast hd)
  have h2 := congrArg (fun j : TwoWays.Joint2 => j.1.x) (uncast hd)
  have h3 := congrArg (fun j : TwoWays.Joint2 => j.1.y) (uncast hs)
  have h4 := congrArg (fun j : TwoWays.Joint2 => j.1.z) (uncast hs)
  rcases a with ⟨ar,ai⟩; rcases b with ⟨br,bi⟩
  rcases c with ⟨cr,ci⟩; rcases d with ⟨dr,di⟩
  have unit : DonorCalibration.gain n = (1,0) ∨ DonorCalibration.gain n = (0,-1) ∨
      DonorCalibration.gain n = (-1,0) ∨ DonorCalibration.gain n = (0,1) := by
    fin_cases n <;> decide +kernel
  rcases unit with hu|hu|hu|hu <;> rw [hu] at h1 h2 <;>
    norm_num [CornerScalar.joint,CornerScalar.num,TwoWays.cmul,
    PrewriteReference.formatRef,TwoWays.singlet] at h1 h2 h3 h4 <;>
    exact ⟨Prod.ext (by omega) (by omega),Prod.ext (by omega) (by omega)⟩

/-- The geometric history itself supplies the signed turn on the second way. -/
theorem on_geometric_source (n : Fin 4) (a b : Amp) (r : Bool) :
    chart n (PrewriteReference.response a b r site site) =
    chart n (row a (if r then GeometricPackets.quarter b else b)) := by
  rw [PrewriteReference.response,GeometricPackets.local_landing,row]

theorem on_original (r a : Bool) (n : Fin 4) :
    chart n ((WriterBoundary.arrival r a).1.2 site site) = SourceComparison.required r n := by
  obtain ⟨_,ref,_,sig⟩ := PrewriteReference.actual r a
  unfold chart SourceComparison.required DonorCalibration.packet
  rw [ref,sig]
  rfl

/-- A native leaf applied to this chart has an exact partial inverse on
    the original owners with their retained shell, on each setting and route. -/
theorem on_leaf (tag : TaggedReturn.Tag) (σ : Fin 4 → Sit) (start0 : σ 0 = start)
    (r a b : Bool) (n : Fin 4) :
    let x := ServedTransfer.trial r a b n
    let inlet := chart n ((WriterBoundary.arrival r a).1.2 site site)
    TaggedReturn.restore tag (TaggedReturn.shell x)
        (GaussianBypass.orient GaussianBypass.adjustment⁻¹
          (leafKM (oneStep σ) (branchLeaf σ (TaggedReturn.index tag)) *ᵥ inlet))
      = some (TaggedReturn.effect tag x) := by
  dsimp only
  rw [on_original]
  exact SourceComparison.return_original tag σ start0 r a b n

end APFOne.OriginalInlet
#print axioms APFOne.OriginalInlet.input_law
#print axioms APFOne.OriginalInlet.faithful
#print axioms APFOne.OriginalInlet.on_geometric_source
#print axioms APFOne.OriginalInlet.on_original
#print axioms APFOne.OriginalInlet.on_leaf
