import PortChannels
import ContactCalibration

set_option autoImplicit false
open APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid APFSib.Place
open APFOne.OccupiedFlight APFOne.TurnWriter
open APFOne.TicksBeforePair (site)

noncomputable section
namespace APFOne.RelativePortPhase

abbrev Mode := V3 × V3 × Ix
def amp (s : St gTwo) (m : Mode) : ℂ := toC (s.1.2 m.1 m.2.1) m.2.2
def donor (b : Bool) (n : Fin 4) := DonorCalibration.calibrated b n
def scalar (n : Fin 4) := PortChannels.gain (DonorCalibration.gain n)

private theorem on_joint (g : ℤ × ℤ) (j : TwoWays.Joint2) (c : Ix) :
    toC (CornerScalar.joint g j) c = PortChannels.gain g * toC j c := by
  rcases c with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    simp [toC,cpart,CornerScalar.joint,CornerScalar.num,TwoWays.cmul,PortChannels.gain,
      Complex.mul_re,Complex.mul_im]

theorem donor_phase (b : Bool) (n : Fin 4) (m : Mode) :
    amp (donor b n) m = scalar n * amp (donor b 0) m := by
  obtain ⟨p,q,c⟩ := m
  change toC ((DonorCalibration.calibrated b n).1.2 p q) c =
    scalar n * toC ((DonorCalibration.calibrated b 0).1.2 p q) c
  rw [(DonorCalibration.maintains b n).2.2,(DonorCalibration.maintains b 0).2.2]
  by_cases hp : p = ReferenceEmitter.port <;> by_cases hq : q = site
  · subst p; subst q
    simp only [onlyAtJ,if_true, and_self, on_joint]
    have id : PortChannels.gain (DonorCalibration.gain 0) = 1 := by
      apply Complex.ext <;> norm_num [PortChannels.gain,DonorCalibration.gain]
    rw [id,one_mul]; rfl
  all_goals
    rcases c with ⟨a,d⟩
    fin_cases a <;> fin_cases d <;> simp [onlyAtJ,hp,hq,toC,cpart,zeroJ] <;>
      change (0 : ℂ) = scalar n * 0 <;> rw [mul_zero]

private theorem scalar_unit (n : Fin 4) : star (scalar n) * scalar n = 1 :=
  PortChannels.gain_of_unit _ (DonorCalibration.unit_gain n)

/-- A matrix entry of the unnormalized pure-state density of a product of
    independently prepared fields. All grid locations and all corners are retained. -/
def tensorEntry (s d : St gTwo) (l k r t : Mode) : ℂ :=
  (amp s l * amp d k) * star (amp s r * amp d t)

theorem independent_product_identical (s : St gTwo) (b : Bool) (n : Fin 4)
    (l k r t : Mode) :
    tensorEntry s (donor b n) l k r t = tensorEntry s (donor b 0) l k r t := by
  unfold tensorEntry
  rw [donor_phase b n k,donor_phase b n t]
  simp only [star_mul']
  calc
    _ = (star (scalar n) * scalar n) *
        ((amp s l * amp (donor b 0) k) * (star (amp s r) * star (amp (donor b 0) t))) := by ring
    _ = _ := by rw [scalar_unit,one_mul]

/-- One off-diagonal entry on the coherent direct sum, taken from the
    original nonzero signal at the origin and the emitted donor at its port. -/
def cross (a b : Bool) (n : Fin 4) : ℂ :=
  amp (GridFollower.terminal false a) (site,site,(0,1)) *
    star (amp (donor b n) (SpatialReceiver.port,site,(0,0)))

theorem cross_values (a b : Bool) (n : Fin 4) :
    cross a b n = (![8,8*Complex.I,-8,-8*Complex.I] : Fin 4 → ℂ) n := by
  have table (i : Fin 4) : DonorCalibration.gain i =
      (![(1,0),(0,-1),(-1,0),(0,1)] : Fin 4 → ℤ × ℤ) i := by fin_cases i <;> rfl
  unfold cross amp donor
  simp only [SpatialReceiver.actual_signal,SpatialReceiver.ports,if_true]
  fin_cases n <;> apply Complex.ext <;>
    norm_num [DonorCalibration.calibrated,ReferenceEmitter.pose,onlyAtJ,DonorCalibration.packet,
      ReferenceEmitter.reference,ReferenceEmitter.port,SpatialReceiver.port,site,
      table,SpatialReceiver.signal,LoadedResult.scale,TwoWays.singlet,
      CornerScalar.joint,CornerScalar.num,TwoWays.cmul,toC,cpart,Complex.mul_re,Complex.mul_im]

end APFOne.RelativePortPhase
#print axioms APFOne.RelativePortPhase.donor_phase
#print axioms APFOne.RelativePortPhase.independent_product_identical
#print axioms APFOne.RelativePortPhase.cross_values
