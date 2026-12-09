import CodedReceiver
import RegisterInput

set_option autoImplicit false
noncomputable section
open Matrix APFSib.Place APFSib.WorldInst APFSib.WorldJoin APFSib.Steering APFSib.MTree
open APFOne.RegisterTransfer APFOne.CodedReceiver
open APFOne.TicksBeforePair (site)
namespace APFOne.GaussianBypass

def beta : ℂ := (1 + Complex.I)/2
def adjustment := beta / scale 2

theorem beta_norm : Complex.normSq beta = 1/2 := by
  norm_num [beta,Complex.normSq_apply,Complex.div_re,Complex.div_im]

private theorem scale_nonzero : scale 2 ≠ 0 := by
  intro e
  have h := CodedReceiver.scale_two
  rw [e] at h
  norm_num at h

theorem adjustment_unit : Complex.normSq adjustment = 1 := by
  simp [adjustment,beta_norm,CodedReceiver.scale_two]

private theorem adjustment_nonzero : adjustment ≠ 0 := by
  intro e
  have h := adjustment_unit
  rw [e] at h
  norm_num at h

/-- A fixed orientation on the protected signal sector. The decoder can undo
    it without knowing which preparation or outcome was used. -/
def encodeG (l r s : Corners) := encode l r (adjustment • s)

theorem bypass_value (l r s : Corners) (c : Fin 2) (h : Ix) :
    encodeG l r s ((c,1),h) = beta * s h := by
  change scale 2 * (adjustment * s h) = beta * s h
  unfold adjustment
  field_simp [scale_nonzero]

theorem corner_weight (l r s : Corners) (h : Ix) :
    (∑ c : Fin 2, ∑ t : Fin 2, Complex.normSq (encodeG l r s ((c,t),h))) =
      Complex.normSq (l h) + Complex.normSq (r h) + Complex.normSq (s h) := by
  rw [encodeG,CodedReceiver.corner_weight]
  simp [Complex.normSq_mul,adjustment_unit]

theorem equal_data (l r s l' r' s' : Corners) :
    encodeG l r s = encodeG l' r' s' ↔ l=l' ∧ r=r' ∧ s=s' := by
  rw [encodeG,encodeG,CodedReceiver.faithful]
  constructor
  · rintro ⟨a,b,e⟩
    exact ⟨a,b,funext fun h => mul_left_cancel₀ adjustment_nonzero (congrFun e h)⟩
  · rintro ⟨rfl,rfl,rfl⟩; exact ⟨rfl,rfl,rfl⟩

def orient (k : ℂ) (v : Vector) : Vector :=
  fun w => if w.1.2 = 0 then v w else k * v w

theorem orient_code (k : ℂ) (l r s : Corners) :
    orient k (encode l r s) = encode l r (k • s) := by
  funext w
  rcases w with ⟨⟨c,t⟩,h⟩
  fin_cases t <;> simp [orient,encode,smul_eq_mul]
  ring

theorem undo (l r s : Corners) :
    orient adjustment⁻¹ (encodeG l r s) = encode l r s := by
  rw [encodeG,orient_code,smul_smul,inv_mul_cancel₀ adjustment_nonzero,one_smul]

theorem equivariant (g : ℂ) (l r s : Corners) :
    encodeG (g • l) (g • r) (g • s) = g • encodeG l r s := by
  unfold encodeG
  rw [← CodedReceiver.phase_equivariant,smul_comm adjustment g]

theorem leaves (σ : Fin 4 → Sit) (atOrigin : σ 0 = start) (l r s : Corners) :
    leafKM (oneStep σ) (branchLeaf σ 25) *ᵥ encodeG l r s = scale 48 • encodeG r l s ∧
    leafKM (oneStep σ) (branchLeaf σ 19) *ᵥ encodeG l r s = (-scale 48) • encodeG l r s :=
  CodedReceiver.leaf_actions σ atOrigin _ _ _

/-- The four required source rays stay distinct after the fixed convention
    change. The scalar allowed here includes all global phases. -/
theorem four_inputs (a b : Bool) (i j : Fin 4) (g : ℂ)
    (h : orient adjustment (RegisterInput.vector a b i) =
      g • orient adjustment (RegisterInput.vector a b j)) : i=j := by
  apply RegisterInput.four_rays a b i j g
  funext w
  have eq := congrFun h w
  by_cases e : w.1.2 = 0
  · simpa [orient,e] using eq
  · change RegisterInput.vector a b i w = g * RegisterInput.vector a b j w
    apply mul_left_cancel₀ adjustment_nonzero
    calc
      _ = g * (adjustment * RegisterInput.vector a b j w) := by simpa [orient,e] using eq
      _ = _ := by ring

end APFOne.GaussianBypass
#print axioms APFOne.GaussianBypass.beta_norm
#print axioms APFOne.GaussianBypass.bypass_value
#print axioms APFOne.GaussianBypass.corner_weight
#print axioms APFOne.GaussianBypass.equal_data
#print axioms APFOne.GaussianBypass.undo
#print axioms APFOne.GaussianBypass.leaves
#print axioms APFOne.GaussianBypass.four_inputs
