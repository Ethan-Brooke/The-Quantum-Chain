/-
APF Foundation Ledger — definition node (the builder, session EthanBrooke-01WrrBvu, 2026-12-15, pass 758; research, record 196)
name: APFOne_TheRoundAsAQuaternionItsActionOnAWaysPartsTheWeylEvolutionAndHamiltonianThePauliMapsAndTheHadamardFrame
title: The round as a quaternion, its action on a way's parts, the Weyl evolution and Hamiltonian, the Pauli maps
 and the Hadamard frame
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-15 15:33 Pacific: "Confirmed - can we derive the last part that's done by
 hand?" The parts left by hand in pass 757 (rows 1647 and 1648): that the slopes fix the first order, and the
 identification with the Weyl equation.
status: DEFINITIONS; research rows under record 196.
statement: (1) act: a quaternion acting on a way's two complex parts, its real part less i times its imaginary parts
 on the walk's three maps. (2) qi, qj, qk: the imaginary units. (3) qStep: a one-axis step as a quaternion, cos t
 plus sin t times a unit. (4) qRound: the round at a real momentum as a quaternion, the first axis's step after the
 third's after the second's. (5) qMom: a real momentum as a pure quaternion. (6) toCk: a real momentum as a complex
 one. (7) weylEvol: the exponential of t times the momentum's quaternion. (8) weylH: the momentum's components on
 the walk's three maps, summed. (9) sx, sy, sz: the standard Pauli maps. (10) sigmaDotK: the momentum's components
 on the standard Pauli maps, summed. (11) hada: the Hadamard frame, unnormalized.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheRoundOnComplexFieldsAPlaneWaveItsSymbolAOneAxisStepInAMapsFrameAndAWaysNumberReadAsTwoComplexNumbers
import Mathlib.Analysis.Normed.Algebra.QuaternionExponential
set_option autoImplicit false

open APFOne.WeylStep
open scoped Quaternion

namespace APFOne.WeylLimit

/-- 1. A quaternion acting on a way's two complex parts: its real part, less i times its three imaginary parts on
`cGx`, `cGy` and `cGz`. -/
def act (q : ℍ[ℝ]) (w : C2) : C2 :=
  ((q.re : ℂ) * w.1 - Complex.I * ((q.imI : ℂ) * (cGx w).1 + (q.imJ : ℂ) * (cGy w).1 + (q.imK : ℂ) * (cGz w).1),
    (q.re : ℂ) * w.2 - Complex.I * ((q.imI : ℂ) * (cGx w).2 + (q.imJ : ℂ) * (cGy w).2 + (q.imK : ℂ) * (cGz w).2))

/-- 2. The three imaginary units. -/
def qi : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
/-- 2. -/
def qj : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
/-- 2. -/
def qk : ℍ[ℝ] := ⟨0, 0, 0, 1⟩

/-- 3. A one-axis step as a quaternion: cos t times one plus sin t times a unit. -/
noncomputable def qStep (t : ℝ) (u : ℍ[ℝ]) : ℍ[ℝ] := Real.cos t • (1 : ℍ[ℝ]) + Real.sin t • u

/-- 4. The round at a real momentum as a quaternion: the step along the first axis after the step along the third
after the step along the second. -/
noncomputable def qRound (k : ℝ × ℝ × ℝ) : ℍ[ℝ] := qStep k.1 qi * qStep k.2.2 qk * qStep k.2.1 qj

/-- 5. A real momentum as a pure quaternion. -/
def qMom (k : ℝ × ℝ × ℝ) : ℍ[ℝ] := ⟨0, k.1, k.2.1, k.2.2⟩

/-- 6. A real momentum as a complex one. -/
def toCk (k : ℝ × ℝ × ℝ) : ℂ × ℂ × ℂ := ((k.1 : ℂ), (k.2.1 : ℂ), (k.2.2 : ℂ))

/-- 7. The Weyl evolution through time t at momentum k: the exponential of t times the momentum's quaternion. -/
noncomputable def weylEvol (k : ℝ × ℝ × ℝ) (t : ℝ) : ℍ[ℝ] := NormedSpace.exp (t • qMom k)

/-- 8. The Weyl Hamiltonian at momentum k on a way's parts, in the walk's maps: k1 `cGx` + k2 `cGy` + k3 `cGz`. -/
def weylH (k : ℝ × ℝ × ℝ) (w : C2) : C2 :=
  ((k.1 : ℂ) * (cGx w).1 + (k.2.1 : ℂ) * (cGy w).1 + (k.2.2 : ℂ) * (cGz w).1,
    (k.1 : ℂ) * (cGx w).2 + (k.2.1 : ℂ) * (cGy w).2 + (k.2.2 : ℂ) * (cGz w).2)

/-- 9. The standard Pauli maps σx, σy and σz on a way's parts. -/
def sx (w : C2) : C2 := (w.2, w.1)
/-- 9. -/
def sy (w : C2) : C2 := (-(Complex.I * w.2), Complex.I * w.1)
/-- 9. -/
def sz (w : C2) : C2 := (w.1, -w.2)

/-- 10. The Weyl Hamiltonian at momentum k in the standard Pauli maps: k1 σx + k2 σy + k3 σz. -/
def sigmaDotK (k : ℝ × ℝ × ℝ) (w : C2) : C2 :=
  ((k.1 : ℂ) * (sx w).1 + (k.2.1 : ℂ) * (sy w).1 + (k.2.2 : ℂ) * (sz w).1,
    (k.1 : ℂ) * (sx w).2 + (k.2.1 : ℂ) * (sy w).2 + (k.2.2 : ℂ) * (sz w).2)

/-- 11. The Hadamard frame, unnormalized: (a, b) to (a + b, a - b). -/
def hada (w : C2) : C2 := (w.1 + w.2, w.1 - w.2)

end APFOne.WeylLimit
