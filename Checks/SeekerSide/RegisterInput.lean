import CodedReceiver
import RelativePortPhase

set_option autoImplicit false
open APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid APFSib.Place
open APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)

noncomputable section
namespace APFOne.RegisterInput
open CodedReceiver (represented encode)
open RelativePortPhase (Mode donor tensorEntry cross)

def source (a b : Bool) (n : Fin 4) : PortExchange.PairState :=
  (GridFollower.terminal false a, donor b n)

def vector (a b : Bool) (n : Fin 4) := represented (source a b n)
def separateData (a b : Bool) (n : Fin 4) (l k r t : Mode) :=
  tensorEntry (GridFollower.terminal false a) (donor b n) l k r t

private theorem cross_injective (a b : Bool) : Function.Injective (cross a b) := by
  intro i j eq
  rw [RelativePortPhase.cross_values,RelativePortPhase.cross_values] at eq
  have re := congrArg Complex.re eq
  have im := congrArg Complex.im eq
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; norm_num at re <;> norm_num at im)

private theorem signal_nz (a : Bool) :
    toC ((GridFollower.terminal false a).1.2 site site) (0,1) ≠ 0 := by
  rw [SpatialReceiver.actual_signal]
  intro h
  have real := congrArg Complex.re h
  norm_num [SpatialReceiver.ports,SpatialReceiver.signal,LoadedResult.scale,TwoWays.singlet,
    CornerScalar.joint,CornerScalar.num,TwoWays.cmul,toC,cpart] at real

/-- One shared global phase is allowed; the fixed nonzero signal supplies
    the relative reference. The four actual inputs give four different rays. -/
theorem four_rays (a b : Bool) (i j : Fin 4) (g : ℂ)
    (same : vector a b i = g • vector a b j) : i = j := by
  change encode _ _ _ = g • encode _ _ _ at same
  rw [← CodedReceiver.phase_equivariant] at same
  obtain ⟨_,rd,rs⟩ := CodedReceiver.faithful.mp same
  let z := toC ((GridFollower.terminal false a).1.2 site site) (0,1)
  have fixe : z = g*z := congrFun rs (0,1)
  have gone : g = 1 := mul_right_cancel₀ (signal_nz a) (fixe.symm.trans (one_mul z).symm)
  rw [gone,one_smul] at rd
  apply cross_injective a b
  unfold RelativePortPhase.cross
  congr 2
  exact congrFun rd (0,0)

def ray (a b : Bool) (i : Fin 4) : Set CodedReceiver.Vector :=
  {w | ∃ g : ℂ, g ≠ 0 ∧ w = g • vector a b i}

/-- Even a joint device with arbitrary processing cannot prepare these
    output rays if its only input is the pair's separate-product density.
    Constant marks/books or a fixed auxiliary can be included in F. -/
theorem no_preparer_from_product (a b : Bool) :
    ¬ ∃ F : (Mode → Mode → Mode → Mode → ℂ) → Set CodedReceiver.Vector,
      ∀ i, F (separateData a b i) = ray a b i := by
  rintro ⟨F,hh⟩
  have eq : separateData a b 1 = separateData a b 0 := by
    funext l k r t
    exact RelativePortPhase.independent_product_identical _ _ _ _ _ _ _
  have both : ray a b 1 = ray a b 0 := (hh 1).symm.trans ((congrArg F eq).trans (hh 0))
  have mem : vector a b 1 ∈ ray a b 1 := ⟨1,one_ne_zero,(one_smul _ _).symm⟩
  rw [both] at mem
  obtain ⟨g,_,eqv⟩ := mem
  exact (by decide : (1 : Fin 4) ≠ 0) (four_rays a b 1 0 g eqv)

end APFOne.RegisterInput
#print axioms APFOne.RegisterInput.four_rays
#print axioms APFOne.RegisterInput.no_preparer_from_product
