/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import MinimalClauses5
import Mathlib.Algebra.Algebra.Hom
import Mathlib.LinearAlgebra.Complex.Module

/-!
**The closing theorem in the chain's own typed words, on the minimal page.**
Section 1 is the chain's target, word for word: what it is for a fragment to have the sound form, the complex form and the far end, that is, that states, measurements and channels are approached. It stands on Mathlib alone there, and does here.
-/

set_option autoImplicit false

namespace Minimal.Target

/-! ## 1. The target, as the chain types it -/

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

/-- 1. Every entry of `A` and `B` differs by less than `ε`, in real part and in imaginary part. -/
def Near {a b : Type} (ε : ℝ) (A B : Matrix a b ℂ) : Prop :=
  ∀ i j, |(A i j - B i j).re| < ε ∧ |(A i j - B i j).im| < ε

/-- 2. Every entry has rational real and imaginary parts. -/
def GaussRat {a b : Type} (M : Matrix a b ℂ) : Prop :=
  ∀ i j, ∃ p q : ℚ, (M i j).re = p ∧ (M i j).im = q

/-- 3. Further K, the closure reading of effect, state and measurement saturation. -/
def KSaturationClosure {F : Fragment} (R : SoundRep F) : Prop :=
  (∀ E : Matrix (Fin R.n) (Fin R.n) ℂ, PosContraction E → ∀ ε : ℝ, 0 < ε → ∃ x, Near ε (R.e x) E) ∧
  (∀ ρ : Matrix (Fin R.n) (Fin R.n) ℂ, Density ρ → ∀ ε : ℝ, 0 < ε → ∃ s, Near ε (R.ρ s) ρ) ∧
  (∀ (k : ℕ) (Es : Fin k → Matrix (Fin R.n) (Fin R.n) ℂ), (∀ i, PosContraction (Es i)) → (∑ i, Es i) = 1 →
    ∀ ε : ℝ, 0 < ε → ∃ (m : F.Ms) (σ : F.Out m ≃ Fin k), ∀ o, Near ε (R.e (F.effectOf m o)) (Es (σ o)))

/-- 4. Further K, the Gaussian-rational reading of effect, state and measurement saturation. -/
def KSaturationRational {F : Fragment} (R : SoundRep F) : Prop :=
  (∀ E : Matrix (Fin R.n) (Fin R.n) ℂ, PosContraction E → GaussRat E → ∃ x, R.e x = E) ∧
  (∀ ρ : Matrix (Fin R.n) (Fin R.n) ℂ, Density ρ → GaussRat ρ → ∃ s, R.ρ s = ρ) ∧
  (∀ (k : ℕ) (Es : Fin k → Matrix (Fin R.n) (Fin R.n) ℂ), (∀ i, PosContraction (Es i) ∧ GaussRat (Es i)) →
    (∑ i, Es i) = 1 → ∃ (m : F.Ms) (σ : F.Out m ≃ Fin k), ∀ o, R.e (F.effectOf m o) = Es (σ o))

/-- 5. The strong target held to the closure reading. -/
def StrongTargetClosure (F : Fragment) (P : Processes F) : Prop :=
  ∃ R : SoundRep F, ProcessRep R P ∧ KSaturationClosure R ∧ KProcess R P

/-- 1. Further K, process saturation read as the unitary closure. -/
def KProcessUnitary {F : Fragment} (R : SoundRep F) (P : Processes F) : Prop :=
  ∀ Q : Matrix (Fin R.n) (Fin R.n) ℂ, ct Q * Q = 1 → ∀ ε : ℝ, 0 < ε →
    ∃ p : P.Pr, ∀ s, Near ε (R.ρ (P.act p s)) (Q * R.ρ s * ct Q)

/-- 2. The far end. -/
def StrongTargetAsRuled (F : Fragment) (P : Processes F) : Prop :=
  ∃ R : SoundRep F, ProcessRep R P ∧ KSaturationClosure R ∧ KProcessUnitary R P

/-- The far end's complex sound form, on one carrier: items (i) to (iv), with the readout algebra `A`
represented faithfully on the same carrier, every effect in its image, and its image closed under
multiplication by `i`. -/
structure ComplexReadoutRep (F : Fragment) (A : Type) [Ring A] [Algebra ℝ A] where
  /-- Items (i) to (iv). -/
  R : SoundRep F
  /-- The readout algebra's representation, as real algebras. -/
  π : A →ₐ[ℝ] Matrix (Fin R.n) (Fin R.n) ℂ
  /-- Faithful: one to one. -/
  faithful : Function.Injective π
  /-- Every effect lies in the image. -/
  effects_in_image : ∀ x, ∃ a : A, π a = R.e x
  /-- The image is closed under multiplication by `i`. -/
  image_closed_under_i : ∀ a : A, ∃ a' : A, π a' = Complex.I • π a

/-- The target, complex sound form: the fragment has such a representation with readout algebra `A`. -/
def ComplexSoundTarget (F : Fragment) (A : Type) [Ring A] [Algebra ℝ A] : Prop :=
  Nonempty (ComplexReadoutRep F A)

end Minimal.Target

open Matrix hiding vec
open Complex Filter Topology
open scoped ComplexOrder Kronecker

namespace Minimal.Stages

open Simple (Bits turn Step step steps val done self cut cut_near root size_nonneg size_zero sum_of_units)

variable [Movers] {k m n : ℕ}

/-! ## The closing theorem, as the chain writes the target -/

theorem tr_is (M : Matrix (Fin n) (Fin n) ℂ) : Target.tr M = M.trace := rfl
theorem ct_is {a b : Type} (M : Matrix a b ℂ) : Target.ct M = Mᴴ := rfl

theorem pos_is (M : Matrix (Fin n) (Fin n) ℂ) : Target.Pos M ↔ M.PosSemidef := by
  have form : ∀ v : Fin n → ℂ, ∑ i, ∑ j, star (v i) * M i j * v j = star v ⬝ᵥ M *ᵥ v := fun v => by
    simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply, mul_assoc]
  constructor
  · rintro ⟨h, p⟩
    have hM : M.IsHermitian := Matrix.IsHermitian.ext fun i j => (h j i).symm ▸ by simp
    refine PosSemidef.of_dotProduct_mulVec_nonneg hM fun x => Complex.le_def.mpr ⟨?_, ?_⟩
    · have := p x; rw [form] at this; simpa using this
    · have : (star x ⬝ᵥ M *ᵥ x).im = 0 := hM.im_star_dotProduct_mulVec_self x
      simpa using this.symm
  · intro h
    refine ⟨fun i j => (h.1.apply j i).symm, fun v => ?_⟩
    rw [form]; simpa using (Complex.le_def.mp (h.dotProduct_mulVec_nonneg v)).1

/-- a question: an event that no state gives more than the whole -/
def Question (n : ℕ) : Type := {q : ℕ × Event n // 1 ≤ q.1 ∧ ∀ F, Live F → share q.1 q.2 F ≤ 1}
/-- a measurement: events whose shares come to the whole on every state -/
def Measurement (n : ℕ) : Type := Σ k : ℕ, {q : ℕ × (Fin k → Event n) // 1 ≤ q.1 ∧ ∀ F, Live F → ∑ x, share q.1 (q.2 x) F = 1}
/-- a change: an event whose share is the whole on every state -/
def Change (n : ℕ) : Type := {q : ℕ × Event n // 1 ≤ q.1 ∧ ∀ F, Live F → share q.1 q.2 F = 1}

theorem share_nonneg (N : ℕ) (E : Event n) (F : State n) (h : Live F) : 0 ≤ share N E F := by
  have := (act_pos N E _ (density_is h).1).trace_nonneg
  rw [← ((k5 n).share_is N E F h).2] at this
  exact Complex.zero_le_real.mp this

/-- **the page's fragment** -/
noncomputable def fragment (n : ℕ) : Target.Fragment where
  St := {F : State n // Live F}
  Ef := Question n
  Ms := Measurement n
  Out M := Fin M.1
  outFin _ := inferInstance
  effectOf M x := ⟨(M.2.1.1, M.2.1.2 x), M.2.2.1, fun F h =>
    (Finset.single_le_sum (f := fun x => share M.2.1.1 (M.2.1.2 x) F) (fun _ _ => share_nonneg _ _ F h) (Finset.mem_univ x)).trans_eq (M.2.2.2 F h)⟩
  weight F q := share q.1.1 q.1.2 F.1

theorem whole_of_sum {k : ℕ} (N : ℕ) (E : Fin k → Event n) (h : ∀ F, Live F → ∑ x, share N (E x) F = 1) : ∑ x, asks N (E x) = 1 := by
  -- all the events taken together are one event, and its share is the whole
  let J : Event n := (List.ofFn E).flatten
  have w : asks N J = ∑ x, asks N (E x) := by
    have : ∀ L : List (Event n), weigh L.flatten = (L.map weigh).sum := fun L => by
      induction L with
      | nil => rfl
      | cons A L ih => rw [List.flatten_cons, List.map_cons, List.sum_cons, ← ih]; simp [weigh]
    rw [asks, this, List.map_ofFn, List.sum_ofFn, Finset.smul_sum]; rfl
  rw [← w, ← (k5 n).whole]
  intro F hF
  have e := share_eq N J hF
  rw [w, Finset.mul_sum, trace_sum, ← Finset.sum_congr rfl fun x _ => share_eq N (E x) hF] at e
  rw [← h F hF]; exact_mod_cast e

noncomputable def sound (n : ℕ) : Target.SoundRep (fragment n) where
  n := n
  ρ F := density F.1
  e q := asks q.1.1 q.1.2
  effects_pos q := ⟨(pos_is _).mpr (asks_pos _ _), (pos_is _).mpr (((k5 n).no_more _ _).1.mp q.2.2)⟩
  states_density F := ⟨(pos_is _).mpr (density_is F.2).1, (density_is F.2).2⟩
  meas_sum M := whole_of_sum M.2.1.1 M.2.1.2 M.2.2.2
  weight_trace F _ := share_is _ _ F.2

theorem made_live (p : Change n) (F : State n) (h : Live F) : Live (made p.1.2 F) := by
  have e := (k5 n).made_is p.1.1 p.1.2 F h
  rw [p.2.2 F h] at e
  have t := ((k5 n).share_is p.1.1 p.1.2 F h).2
  rw [p.2.2 F h, e, trace_smul] at t
  rw [live_iff]; intro h0
  rw [density, h0, _root_.inv_zero, zero_smul, trace_zero, smul_zero] at t
  simp at t

noncomputable def changes (n : ℕ) : Target.Processes (fragment n) where
  Pr := Change n
  act p F := ⟨made p.1.2 F.1, made_live p F.1 F.2⟩

theorem changed (p : Change n) (F : State n) (h : Live F) : density (made p.1.2 F) = act p.1.1 p.1.2 (density F) := by
  rw [(k5 n).made_is _ _ F h, p.2.2 F h]; simp

theorem root_of (N : ℕ) : ((Real.sqrt ((N : ℝ)⁻¹) : ℝ) : ℂ) * ((Real.sqrt ((N : ℝ)⁻¹) : ℝ) : ℂ) = (N : ℂ)⁻¹ := by
  rw [← ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl

/-- (vi) every change is a channel -/
theorem every_change_is_a_channel (n : ℕ) : Target.ProcessRep (sound n) (changes n) := by
  intro p
  let c : ℂ := ((Real.sqrt ((p.1.1 : ℝ)⁻¹) : ℝ) : ℂ)
  have cs : star c = c := by simp only [c, star_def, conj_ofReal]
  have sums : ∀ (f : Merged n → Matrix (Fin n) (Fin n) ℂ) (E : Event n), ∑ i : Fin E.length, f (E.get i) = (E.map f).sum := fun f E => by
    conv_rhs => rw [← List.ofFn_get E, List.map_ofFn, List.sum_ofFn]
    rfl
  refine ⟨p.1.2.length, fun i => c • mat (p.1.2.get i), ?_, fun F => ?_⟩
  · have : ∀ i, Target.ct (c • mat (p.1.2.get i)) * (c • mat (p.1.2.get i)) = (p.1.1 : ℂ)⁻¹ • ((mat (p.1.2.get i))ᴴ * mat (p.1.2.get i)) := fun i => by
      rw [ct_is, conjTranspose_smul, smul_mul_smul_comm, cs, root_of]
    refine (Finset.sum_congr rfl fun i _ => this i).trans ?_
    rw [← Finset.smul_sum, sums (fun S => (mat S)ᴴ * mat S)]
    exact ((k5 n).whole p.1.1 p.1.2).mp p.2.2
  · have : ∀ i, (c • mat (p.1.2.get i)) * density F.1 * Target.ct (c • mat (p.1.2.get i)) = (p.1.1 : ℂ)⁻¹ • (mat (p.1.2.get i) * density F.1 * (mat (p.1.2.get i))ᴴ) := fun i => by
      rw [ct_is, conjTranspose_smul, Matrix.smul_mul, smul_mul_smul_comm, cs, root_of]
    show density (made p.1.2 F.1) = ∑ i, (c • mat (p.1.2.get i)) * density F.1 * Target.ct (c • mat (p.1.2.get i))
    refine Eq.trans ?_ (Finset.sum_congr rfl fun i _ => this i).symm
    rw [← Finset.smul_sum, sums (fun S => mat S * density F.1 * (mat S)ᴴ), changed p F.1 F.2]; rfl

theorem near_of {a b : Type} {δ : ℝ} {A B : Matrix a b ℂ} (h : ∀ i j, ‖A i j - B i j‖ < δ) : Target.Near δ A B :=
  fun i j => ⟨(abs_re_le_norm _).trans_lt (h i j), (abs_im_le_norm _).trans_lt (h i j)⟩

/-- **the page meets the far end in the chain's own words** -/
theorem far_end (n : ℕ) : Target.StrongTargetAsRuled (fragment n) (changes n) := by
  refine ⟨sound n, every_change_is_a_channel n, ⟨fun (E : Matrix (Fin n) (Fin n) ℂ) hE δ hδ => ?_, fun (ρ : Matrix (Fin n) (Fin n) ℂ) hρ δ hδ => ?_,
    fun k (Es : Fin k → Matrix (Fin n) (Fin n) ℂ) hEs h1 δ hδ => ?_⟩, fun (Q : Matrix (Fin n) (Fin n) ℂ) hQ δ hδ => ?_⟩
  · obtain ⟨N, X, h1, h2, h3, -⟩ := (closing n).measurements 1 ![E, 1 - E] (by
      intro x; fin_cases x
      · exact (pos_is _).mp hE.1
      · exact (pos_is _).mp hE.2) (by simp [Fin.sum_univ_two]) δ hδ
    refine ⟨⟨(N, X 0), h1, fun F hF => ?_⟩, near_of fun a b => h3 0 a b⟩
    rw [← h2 F hF]
    exact Finset.single_le_sum (f := fun x => share N (X x) F) (fun x _ => share_nonneg _ _ F hF) (Finset.mem_univ 0)
  · obtain ⟨F, hF, h⟩ := (closing n).states.2 ρ ((pos_is _).mp hρ.1) hρ.2 δ hδ
    exact ⟨⟨F, hF⟩, near_of h⟩
  · obtain _ | k := k
    · -- nothing adds up to one only where there is no ring
      have none : ∀ F : State n, ¬Live F := fun F hF => by
        have := (density_is hF).2
        rw [← Matrix.mul_one (density F), show (1 : Matrix (Fin n) (Fin n) ℂ) = 0 from h1.symm.trans (by rw [Finset.univ_eq_empty]; rfl)] at this; simp at this
      exact ⟨⟨0, (1, Fin.elim0), le_refl 1, fun F hF => (none F hF).elim⟩, Equiv.refl _, fun o => o.elim0⟩
    · obtain ⟨N, X, h2, h3, h4, -⟩ := (closing n).measurements k Es (fun x => (pos_is _).mp (hEs x).1) h1 δ hδ
      exact ⟨⟨k + 1, (N, X), h2, h3⟩, Equiv.refl _, fun o => near_of (h4 o)⟩
  · obtain ⟨N, X, h2, h3, h4⟩ := (closing n).channels 1 (fun _ => Q) (by rw [Fin.sum_univ_one]; exact hQ) δ hδ
    refine ⟨⟨(N, X), h2, h3⟩, fun F => near_of fun a b => ?_⟩
    have := h4 F.1 F.2 a b
    show ‖density (made X F.1) a b - (Q * density F.1 * Qᴴ) a b‖ < δ
    rw [changed ⟨(N, X), h2, h3⟩ F.1 F.2]; simpa using this

/-- the complex sound form, with every matrix as the readout -/
theorem complex_sound (n : ℕ) : Target.ComplexSoundTarget (fragment n) (Matrix (Fin n) (Fin n) ℂ) :=
  ⟨⟨sound n, AlgHom.id ℝ _, Function.injective_id, fun _ => ⟨_, rfl⟩, fun a => ⟨Complex.I • a, rfl⟩⟩⟩

/-! ## Two places -/

theorem both_asked (q : Question m) (q' : Question n) : ∃ z : Question (m * n), asks z.1.1 z.1.2 = beside (asks q.1.1 q.1.2) (asks q'.1.1 q'.1.2) := by
  obtain ⟨M, Z, h1, h2, -⟩ := (k4 m n).together q.1.1 q'.1.1 q.1.2 q'.1.2 q.2.1 q'.2.1
  refine ⟨⟨(M, Z), h1, ((k5 (m * n)).no_more M Z).1.mpr ?_⟩, h2⟩
  have a := asks_pos q'.1.1 q'.1.2
  have b := ((k5 m).no_more _ _).1.mp q.2.2; have c := ((k5 n).no_more _ _).1.mp q'.2.2
  have e : 1 - asks M Z = beside (1 - asks q.1.1 q.1.2) (asks q'.1.1 q'.1.2) + beside 1 (1 - asks q'.1.1 q'.1.2) := by
    have e1 := beside_add_left (1 - asks q.1.1 q.1.2) (asks q.1.1 q.1.2) (asks q'.1.1 q'.1.2)
    have e2 := beside_add_right (1 : Matrix (Fin m) (Fin m) ℂ) (1 - asks q'.1.1 q'.1.2) (asks q'.1.1 q'.1.2)
    rw [sub_add_cancel] at e1 e2
    rw [h2, ← beside_one (m := m) (n := n), e2, e1]; abel
  rw [e]; exact (beside_pos b a).add (beside_pos PosSemidef.one c)

noncomputable def theTwo (m n : ℕ) : Target.Composite where
  A := fragment m
  B := fragment n
  AB := fragment (m * n)
  pairSt F G := ⟨pairStates F.1 G.1, live_pairs F.2 G.2⟩
  pairEf q q' := (both_asked q q').choose

/-- rings of the two together, named in pairs -/
def named (m n : ℕ) : Matrix (Fin m × Fin n) (Fin (m * n)) ℂ := of fun p a => if finProdFinEquiv p = a then 1 else 0

theorem named_mul (M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) : (named m n)ᴴ * M * named m n = M.submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
  ext a b
  have h : ∀ (p : Fin m × Fin n) (c : Fin (m * n)), named m n p c = if p = finProdFinEquiv.symm c then 1 else 0 := fun p c => by simp only [named, of_apply, Equiv.eq_symm_apply]
  simp [mul_apply, h, apply_ite]

/-- **(v) two places compose by the whole tensor product** -/
theorem the_two_compose (m n : ℕ) : ∃ R : Target.CompositeRep (theTwo m n), Target.KTensor R := by
  have h : ∀ (p : Fin m × Fin n) (c : Fin (m * n)), named m n p c = if p = finProdFinEquiv.symm c then 1 else 0 := fun p c => by simp only [named, of_apply, Equiv.eq_symm_apply]
  have iso : (named m n)ᴴ * named m n = 1 := by
    have := named_mul (m := m) (n := n) 1; rwa [Matrix.mul_one, submatrix_one_equiv] at this
  refine ⟨⟨sound m, sound n, sound (m * n), named m n, iso, fun (a : Question m) (b : Question n) => ?_⟩, ?_⟩
  · refine ((both_asked a b).choose_spec).trans ?_
    exact (named_mul (kroneckerMap (· * ·) (asks a.1.1 a.1.2) (asks b.1.1 b.1.2))).symm
  · show named m n * (named m n)ᴴ = 1
    ext p q
    rw [mul_apply, Finset.sum_eq_single (finProdFinEquiv p) (fun c _ hc => by rw [h, if_neg (fun e => hc (by rw [e, Equiv.apply_symm_apply])), zero_mul]) (by simp)]
    simp [h, one_apply, eq_comm]

end Minimal.Stages

#print axioms Minimal.Stages.far_end
#print axioms Minimal.Stages.the_two_compose
