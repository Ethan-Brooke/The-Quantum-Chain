/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 138
name: APFSeeker_the_ring_response_statements_for_held_ring_and_original_service
title: Ring response in the held ring and original service
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 138, RingResponse138.lean and its original source and build records.
statement: Already the two occupied preparations before/after knocking ring zero separate the relay from every fixed word of knocks and permutations on the two ring coordinates.
-/
import Definitions.Def_APFSeeker_TheRingResponseForHeldRingAndOriginalService

set_option autoImplicit false

namespace Seeker.RingResponse138

open APFOccupant.RingWords APFOccupant.AnyRings APFOccupant.RingWordsSpread Matrix

open APFPaper5.K1.SideAndRing (held)

open Seeker.Domain089 (context89 family89 afterService89)

open Seeker.Pair083 (named83)

private theorem inputDifference (m : Seeker.Contact.Memory) (k : Fin 2)
    (h : held (context89 m k)) :
    reading (Knock132.afterMem k m) - reading m =
      Pi.single k (reading (Knock132.afterMem k m) k - reading m k) := by
  funext j
  by_cases eq : j = k
  · subst j
    simp
  · simp [Pi.single_eq_of_ne eq, (Knock132.coordinates k m h).2 j eq, reading]

/-- Change at output r equals column (r,k) times the actual nonzero input change. -/
theorem response (M : Matrix (Fin 2) (Fin 2) ℂ) (m : Seeker.Contact.Memory)
    (k r : Fin 2) (h : held (context89 m k)) :
    (M *ᵥ reading (Knock132.afterMem k m)) r - (M *ᵥ reading m) r =
      M r k * (reading (Knock132.afterMem k m) k - reading m k) := by
  change (M *ᵥ reading (Knock132.afterMem k m) - M *ᵥ reading m) r = _
  rw [← Matrix.mulVec_sub, inputDifference m k h, Matrix.mulVec_single]
  rfl

/-- Agreement on the occupied baseline and just one knock identifies its whole column. -/
theorem columnIdentified (A B : Matrix (Fin 2) (Fin 2) ℂ) (m : Seeker.Contact.Memory)
    (k : Fin 2) (h : held (context89 m k))
    (base : A *ᵥ reading m = B *ᵥ reading m)
    (turn : A *ᵥ reading (Knock132.afterMem k m) = B *ᵥ reading (Knock132.afterMem k m)) :
    ∀ r, A r k = B r k := by
  intro r
  apply mul_right_cancel₀ (sub_ne_zero.mpr (Knock132.chosen_changes k m h))
  rw [← response A m k r h, ← response B m k r h, base, turn]

/-- The two admitted alternatives at one settled cut suffice for linear-response uniqueness. -/
theorem identified (A B : Matrix (Fin 2) (Fin 2) ℂ) (m : Seeker.Contact.Memory)
    (hs : ∀ k, held (context89 m k))
    (base : A *ᵥ reading m = B *ᵥ reading m)
    (turns : ∀ k, A *ᵥ reading (Knock132.afterMem k m) =
                    B *ᵥ reading (Knock132.afterMem k m)) : A = B := by
  ext r k
  exact columnIdentified A B m k (hs k) base (turns k) r

/-- A zero matrix entry is exactly equality of the two observed numerical predictions. -/
theorem zeroIffUnchanged (A : Matrix (Fin 2) (Fin 2) ℂ) (m : Seeker.Contact.Memory)
    (k r : Fin 2) (h : held (context89 m k)) :
    A r k = 0 ↔ (A *ᵥ reading (Knock132.afterMem k m)) r = (A *ᵥ reading m) r := by
  constructor
  · intro zero
    apply sub_eq_zero.mp
    rw [response A m k r h, zero, zero_mul]
  · intro same
    have eq := response A m k r h
    rw [same, sub_self] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_right
      (sub_ne_zero.mpr (Knock132.chosen_changes k m h))

/-- Both outgoing channels respond to the unit on heading k exactly when both predictions
    change across the actual single-ring intervention. -/
theorem openIffBothChange (A : Matrix (Fin 2) (Fin 2) ℂ) (m : Seeker.Contact.Memory)
    (k : Fin 2) (h : held (context89 m k)) :
    (∀ r, A r k ≠ 0) ↔ ∀ r, (A *ᵥ reading (Knock132.afterMem k m)) r ≠
                              (A *ᵥ reading m) r := by
  constructor <;> intro hp r
  · exact (not_congr (zeroIffUnchanged A m k r h)).mp (hp r)
  · exact (not_congr (zeroIffUnchanged A m k r h)).mpr (hp r)

/-- No leakage to the other heading after three applications is detected at two occupied
    inputs. Reading A^3 as physical evolution would additionally require a composable
    original process with the indicated field action at every reached intermediate cut. -/
theorem threeStepIff (A : Matrix (Fin 2) (Fin 2) ℂ) (m : Seeker.Contact.Memory)
    (h : held (context89 m 0)) :
    ((A ^ 3) *ᵥ Pi.single 0 1) 1 = 0 ↔
      ((A ^ 3) *ᵥ reading (Knock132.afterMem 0 m)) 1 = ((A ^ 3) *ᵥ reading m) 1 := by
  simpa [Matrix.mulVec_single] using zeroIffUnchanged (A ^ 3) m 0 1 h

/-- The candidate in the comparison is exactly the supplied MarkWorld relay in its two ports. -/
theorem nativeRelay (q : APFPaper6.TurnRule3.Num4) :
    ports (APFPaper6.MarkWorld.relay q) = relay *ᵥ ports q := by
  funext k
  fin_cases k <;>
    simp [ports, relay, APFPaper6.MarkWorld.relay, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      mul_add, ← mul_assoc, Complex.I_mul_I] <;> ring

/-- Already the two occupied preparations before/after knocking ring zero separate the relay
    from every fixed word of knocks and permutations on the two ring coordinates. -/
theorem noRingWord (m : Seeker.Contact.Memory) (h : held (context89 m 0))
    (w : List (RMove 2)) :
    ¬ (ract w *ᵥ reading m = relay *ᵥ reading m ∧
       ract w *ᵥ reading (Knock132.afterMem 0 m) = relay *ᵥ reading (Knock132.afterMem 0 m)) := by
  rintro ⟨base, turn⟩
  have col := columnIdentified (ract w) relay m 0 h base turn
  have h0 : ract w 0 0 ≠ 0 := by rw [col 0]; exact one_ne_zero
  have h1 : ract w 1 0 ≠ 0 := by rw [col 1]; exact one_ne_zero
  have bad := every_ring_words_matrix_has_one_ring_per_column w 0 0 1 h0 h1
  exact (by decide : (0 : Fin 2) ≠ 1) bad

end Seeker.RingResponse138
