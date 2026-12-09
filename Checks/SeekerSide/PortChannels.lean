import TwistedExchange
import Definitions.Def_APFSib_TheJointAtAPlaceAsFourComplexNumbersAndTheMatricesOfWhatActsOnIt
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace

/-! The two ports are a direct sum. Only the independent auxiliary space is tensored on. -/
set_option autoImplicit false
open Matrix APFPaper6 APFSib.Place APFOne.TwistedExchange
open scoped Kronecker ComplexOrder

noncomputable section
namespace APFOne.PortChannels

def gain (u : Gain) : ℂ := ⟨u.1, u.2⟩
def M (k : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, k], ![star k, 0]]

private theorem gain_conj (u : Gain) : gain (conj u) = star (gain u) := by
  apply Complex.ext <;> simp [gain, conj]

private theorem gain_on_corner (u : Gain) (j : TwoWays.Joint2) (c : Ix) :
    toC (CornerScalar.joint u j) c = gain u * toC j c := by
  rcases c with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    simp [toC, cpart, CornerScalar.joint, CornerScalar.num, TwoWays.cmul, gain,
      Complex.mul_re, Complex.mul_im]

/-- The two entries are the same actual corner from the two full grids, at the named port. -/
def cornerPair (x : PortExchange.PairState) (c : Ix) : Fin 2 → ℂ :=
  ![toC (atPort x.1) c, toC (atPort x.2) c]

/-- The abstract two-port matrix is the literal map induced on every corner of the original
integer-valued ports. This equality holds for every pair of full grid states. -/
theorem literal_port_action (u : Gain) (x : PortExchange.PairState) (c : Ix) :
    cornerPair (exchange u x) c = M (gain u) *ᵥ cornerPair x c := by
  obtain ⟨hl, hr⟩ := transferred u x
  funext i
  fin_cases i <;> simp [cornerPair, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    hl, hr, gain_on_corner, gain_conj]

theorem gain_of_unit (u : Gain) (hu : unit u) : star (gain u) * gain u = 1 := by
  change u.1 ^ 2 + u.2 ^ 2 = 1 at hu
  have h : (u.1 : ℝ) ^ 2 + (u.2 : ℝ) ^ 2 = 1 := by exact_mod_cast hu
  apply Complex.ext <;> simp [gain, Complex.mul_re, Complex.mul_im] <;> nlinarith

theorem port_unitary (k : ℂ) (hk : star k * k = 1) :
    M k ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
  have hk' : k * star k = 1 := by rw [mul_comm]; exact hk
  apply Unitary.mem_iff.mpr
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, M, Matrix.mul_apply,
      Fin.sum_univ_two] <;> first | exact hk | exact hk'

variable (α : Type*) [Fintype α] [DecidableEq α]

def extended (k : ℂ) : Matrix (Fin 2 × α) (Fin 2 × α) ℂ := M k ⊗ₖ (1 : Matrix α α ℂ)

theorem auxiliary_unitary (k : ℂ) (hk : star k * k = 1) :
    extended α k ∈ unitary (Matrix (Fin 2 × α) (Fin 2 × α) ℂ) := by
  have hu := port_unitary k hk
  have hl : (M k)ᴴ * M k = 1 := hu.1
  have hr : M k * (M k)ᴴ = 1 := hu.2
  apply Unitary.mem_iff.mpr
  constructor <;> simp only [Matrix.star_eq_conjTranspose, extended,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    hl, hr, one_mul, Matrix.one_kronecker_one]

def channel (k : ℂ) (ρ : Matrix (Fin 2 × α) (Fin 2 × α) ℂ) :=
  extended α k * ρ * (extended α k)ᴴ

/-- Preserves every positive semidefinite input (including correlated port and auxiliary
inputs), and preserves the trace of every matrix. -/
def Laws (k : ℂ) : Prop :=
  ∀ ρ : Matrix (Fin 2 × α) (Fin 2 × α) ℂ, (ρ.PosSemidef → (channel α k ρ).PosSemidef) ∧ (channel α k ρ).trace = ρ.trace

theorem auxiliary_laws (k : ℂ) (hk : star k * k = 1) : Laws α k := by
  intro ρ
  have hl : (extended α k)ᴴ * extended α k = 1 := (auxiliary_unitary α k hk).1
  constructor
  · exact fun h => h.mul_mul_conjTranspose_same _
  · rw [channel, Matrix.trace_mul_cycle, hl, one_mul]

theorem straight_and_quarter : Laws α (gain (1,0)) ∧ Laws α (gain (0,1)) :=
  ⟨auxiliary_laws α _ (gain_of_unit _ (by norm_num [unit, TwistedExchange.normSq])),
   auxiliary_laws α _ (gain_of_unit _ (by norm_num [unit, TwistedExchange.normSq]))⟩

end APFOne.PortChannels

#print axioms APFOne.PortChannels.literal_port_action
#print axioms APFOne.PortChannels.gain_of_unit
#print axioms APFOne.PortChannels.port_unitary
#print axioms APFOne.PortChannels.auxiliary_unitary
#print axioms APFOne.PortChannels.auxiliary_laws
#print axioms APFOne.PortChannels.straight_and_quarter
