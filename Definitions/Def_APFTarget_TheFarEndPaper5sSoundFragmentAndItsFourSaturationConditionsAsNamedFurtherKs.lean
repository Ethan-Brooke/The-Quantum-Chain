/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-28; not gated, not reviewed)
name: APFTarget_TheFarEndPaper5sSoundFragmentAndItsFourSaturationConditionsAsNamedFurtherKs
title: The far end, stated: a finite fragment's operational data, a finite complex representation meeting items (i) to (vi) of Paper 5's finite-fragment soundness theorem, and the four further conditions of its strong saturation form, named as further Ks
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 11:57 Pacific: "Do the housekeeping, then start the far end: the
 target theorem with Paper 5's four saturation conditions as named Ks". Paper 5 Supplement v7.33,
 "Ledger-complete finite-fragment quantum soundness" (items (i) to (vi)) and its corollary "Strong saturation
 form": "If one additionally proves uniform global finite rank, effect/state/measurement saturation, tensor
 faithfulness, and process saturation, then the physical theory is exactly the full finite-dimensional
 mathematical quantum model." Its "Global saturated finite quantum representation" corollary.
status: SUPPLIED. Names for the target only. Nothing here is a world, and nothing here is derived. The
 representation is taken on one complex carrier of finite rank n; Paper 5's direct sum of blocks is the case of a
 block-diagonal carrier, not singled out here. Composites are read as compressions of the tensor product by an
 isometry, and processes through Kraus families; these two readings are this seat's.
statement: in words. tr is the trace. Herm and Pos are hermitian and positive. PosContraction and Density are a
 positive contraction and a density matrix. kron is the tensor product of two matrices, ct the conjugate transpose.
 Fragment is a finite fragment's operational data: its states, effects, measurements with finitely many outcomes
 each, the effect of each outcome, and the world's weight of an effect on a state. SoundRep is a representation
 meeting items (i) to (iv): each effect a positive contraction, each state a density matrix, the effects of each
 measurement summing to one, and the weight of an effect on a state the real part of the trace of their product.
 CompositeRep is item (v): a composite's effects of product form are the tensor products compressed by an
 isometry. ProcessRep is item (vi): each deterministic process acts through a Kraus family summing to one. The
 four further Ks: KRank, one rank for every context; KSaturation, every positive contraction an effect, every
 density matrix a state and every family of positive contractions summing to one a measurement; KTensor, the
 compressing isometry is unitary; KProcess, every Kraus family summing to one is the action of a process.
 SoundTarget and StrongTarget are the target in its sound and strong forms. fullModel is the full finite quantum
 model of rank n, as a fragment.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged. Item (iv) is typed as a trace rule
 on the world's weights and names nothing further.
-/
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false

namespace APFTarget

/-- The trace: the sum of the entries on the diagonal. -/
def tr {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : ℂ := ∑ i, M i i

/-- The conjugate transpose. -/
def ct {a b : Type} (M : Matrix a b ℂ) : Matrix b a ℂ := fun i j => star (M j i)

/-- Hermitian: each entry is the conjugate of its mirror entry. -/
def Herm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Prop := ∀ i j, M j i = star (M i j)

/-- Positive: hermitian, and `v* M v` has a real part at least nought for every vector `v`. -/
def Pos {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  Herm M ∧ ∀ v : Fin n → ℂ, 0 ≤ (∑ i, ∑ j, star (v i) * M i j * v j).re

/-- A positive contraction: positive, and one minus it positive. -/
def PosContraction {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Prop := Pos M ∧ Pos (1 - M)

/-- A density matrix: positive, of trace one. -/
def Density {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Prop := Pos M ∧ tr M = 1

/-- The tensor product of two matrices. -/
def kron {a b c d : Type} (A : Matrix a b ℂ) (B : Matrix c d ℂ) : Matrix (a × c) (b × d) ℂ :=
  fun p q => A p.1 q.1 * B p.2 q.2

/-- A finite fragment's operational data, as a world supplies it. -/
structure Fragment where
  St : Type
  Ef : Type
  Ms : Type
  Out : Ms → Type
  outFin : ∀ m, Fintype (Out m)
  effectOf : (m : Ms) → Out m → Ef
  weight : St → Ef → ℝ

/-- Items (i) to (iv) of Paper 5's soundness theorem, on one carrier of rank `n`. -/
structure SoundRep (F : Fragment) where
  n : ℕ
  ρ : F.St → Matrix (Fin n) (Fin n) ℂ
  e : F.Ef → Matrix (Fin n) (Fin n) ℂ
  /-- (i) every effect is a positive contraction. -/
  effects_pos : ∀ x, PosContraction (e x)
  /-- (ii) every state is a density matrix. -/
  states_density : ∀ s, Density (ρ s)
  /-- (iii) the effects of a measurement sum to one. -/
  meas_sum : ∀ m, (@Finset.univ (F.Out m) (F.outFin m)).sum (fun o => e (F.effectOf m o)) = 1
  /-- (iv) the world's weight of an effect on a state is the real part of the trace of their product. -/
  weight_trace : ∀ s x, F.weight s x = (tr (ρ s * e x)).re

/-- A composite of two fragments: its states and effects of product form. -/
structure Composite where
  A : Fragment
  B : Fragment
  AB : Fragment
  pairSt : A.St → B.St → AB.St
  pairEf : A.Ef → B.Ef → AB.Ef

/-- Item (v): the composite's effects of product form are the tensor products compressed by an isometry. -/
structure CompositeRep (K : Composite) where
  RA : SoundRep K.A
  RB : SoundRep K.B
  RAB : SoundRep K.AB
  V : Matrix (Fin RA.n × Fin RB.n) (Fin RAB.n) ℂ
  isometry : ct V * V = 1
  product_effects : ∀ a b, RAB.e (K.pairEf a b) = ct V * kron (RA.e a) (RB.e b) * V

/-- A fragment's deterministic processes. -/
structure Processes (F : Fragment) where
  Pr : Type
  act : Pr → F.St → F.St

/-- Item (vi): every deterministic process acts through a Kraus family summing to one. -/
def ProcessRep {F : Fragment} (R : SoundRep F) (P : Processes F) : Prop :=
  ∀ p : P.Pr, ∃ (r : ℕ) (K : Fin r → Matrix (Fin R.n) (Fin R.n) ℂ),
    (∑ i, ct (K i) * K i) = 1 ∧ ∀ s, R.ρ (P.act p s) = ∑ i, K i * R.ρ s * ct (K i)

/-- Further K: uniform global finite rank. One rank for the representation of every context. -/
def KRank {G : Type} {F : G → Fragment} (R : ∀ g, SoundRep (F g)) : Prop := ∃ n : ℕ, ∀ g, (R g).n = n

/-- Further K: effect, state and measurement saturation. -/
def KSaturation {F : Fragment} (R : SoundRep F) : Prop :=
  (∀ E : Matrix (Fin R.n) (Fin R.n) ℂ, PosContraction E → ∃ x, R.e x = E) ∧
  (∀ ρ : Matrix (Fin R.n) (Fin R.n) ℂ, Density ρ → ∃ s, R.ρ s = ρ) ∧
  (∀ (k : ℕ) (Es : Fin k → Matrix (Fin R.n) (Fin R.n) ℂ), (∀ i, PosContraction (Es i)) → (∑ i, Es i) = 1 →
    ∃ (m : F.Ms) (σ : F.Out m ≃ Fin k), ∀ o, R.e (F.effectOf m o) = Es (σ o))

/-- Further K: tensor faithfulness. The compressing isometry is unitary. -/
def KTensor {K : Composite} (C : CompositeRep K) : Prop := C.V * ct C.V = 1

/-- Further K: process saturation. Every Kraus family summing to one is the action of a process. -/
def KProcess {F : Fragment} (R : SoundRep F) (P : Processes F) : Prop :=
  ∀ (r : ℕ) (K : Fin r → Matrix (Fin R.n) (Fin R.n) ℂ), (∑ i, ct (K i) * K i) = 1 →
    ∃ p : P.Pr, ∀ s, R.ρ (P.act p s) = ∑ i, K i * R.ρ s * ct (K i)

/-- The target, sound form: the fragment has a representation meeting items (i) to (iv). -/
def SoundTarget (F : Fragment) : Prop := Nonempty (SoundRep F)

/-- The target, strong form for one fragment and its processes: items (i) to (iv) and (vi), with
KSaturation and KProcess. KRank and KTensor are said of families and composites. -/
def StrongTarget (F : Fragment) (P : Processes F) : Prop :=
  ∃ R : SoundRep F, ProcessRep R P ∧ KSaturation R ∧ KProcess R P

/-- The full finite quantum model of rank `n`, as a fragment: its states are the density matrices, its
effects the positive contractions, its measurements the finite families of positive contractions summing
to one, and its weight the real part of the trace of the product. -/
def fullModel (n : ℕ) : Fragment where
  St := {ρ : Matrix (Fin n) (Fin n) ℂ // Density ρ}
  Ef := {E : Matrix (Fin n) (Fin n) ℂ // PosContraction E}
  Ms := Σ k : ℕ, {Es : Fin k → Matrix (Fin n) (Fin n) ℂ // (∀ i, PosContraction (Es i)) ∧ (∑ i, Es i) = 1}
  Out := fun m => Fin m.1
  outFin := fun _ => inferInstance
  effectOf := fun m o => ⟨m.2.1 o, m.2.2.1 o⟩
  weight := fun s x => (tr (s.1 * x.1)).re

end APFTarget
