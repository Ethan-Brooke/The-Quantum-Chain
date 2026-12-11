/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-28; not gated, not reviewed)
name: APFTarget_TwoReadingsOfSaturationTheClosureReadingAndTheGaussianRationalReadingAndTheStrongTargetHeldToTheClosureReading
title: Two readings of effect, state and measurement saturation that a world with countably many effects can meet: the closure reading, every positive contraction, density matrix and measurement is approached as near as one likes; and the Gaussian-rational reading, every one with Gaussian-rational entries is met exactly; and the strong target held to the closure reading
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 13:36 Pacific: "Proceed as advised", to this seat's advice of 13:13: type
 both readings as named Ks, prove the Gaussian-rational reading gives the closure reading, and hold the far end to the
 closure reading. Sib's MATCHED_READING and MSG_160 of 13:03 (KSaturation as typed fails by counting in any world of
 APF; readings (a) and (b)). Paper 5, Technical Supplement v7.33: "Three independent saturation equalities", the
 definitions of state and measurement completion, and the corollary "Strong saturation form", which state the
 conditions as exact equalities. Pass 277 (row 104), whose KSaturation is the literal equality.
status: SUPPLIED definitions on the far end's target. Nothing is derived from the inputs. Paper 5 states the strong form
 literally; the two readings here are this seat's, on the author's word, and are not Paper 5's wording.
statement: in words.
 1. Near ε A B: every entry of A and B differ, in real part and in imaginary part, by less than ε.
 2. GaussRat M: every entry of M has rational real and imaginary parts.
 3. KSaturationClosure R, the closure reading: every positive contraction is approached, as near as one likes, by an
    effect; every density matrix by a state; and every finite family of positive contractions summing to one by the
    effects of one measurement, outcome by outcome.
 4. KSaturationRational R, the Gaussian-rational reading: every positive contraction with Gaussian-rational entries is
    an effect; every such density matrix is a state; and every finite family of such positive contractions summing to
    one is the effects of one measurement.
 5. StrongTargetClosure F P: the strong target with KSaturation read as the closure reading. KProcess is kept as typed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFTarget_TheFarEndPaper5sSoundFragmentAndItsFourSaturationConditionsAsNamedFurtherKs

set_option autoImplicit false

namespace APFTarget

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

end APFTarget
