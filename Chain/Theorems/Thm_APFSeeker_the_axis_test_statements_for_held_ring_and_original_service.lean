/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 138
name: APFSeeker_the_axis_test_statements_for_held_ring_and_original_service
title: Axis test in the held ring and original service
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 138, AxisTest138.lean and its original source and build records.
statement: Sib's existing classification with its opening and return hypotheses replaced by the populated-branch comparisons. The premises describe computed responses at those inputs. No physical acquisition of the responses is asserted here.
-/
import Definitions.Def_APFSeeker_TheAxisTestForHeldRingAndOriginalService

set_option autoImplicit false

namespace Seeker.AxisTest138

open APFPaper6.TurnRule3 APFPaper6.MarkWorld APFPaper6.TwoWays APFSib.Links Matrix

open APFPaper5.K1.SideAndRing (held)

open Seeker.Domain089 (context89)

open Seeker.RingResponse138 (reading ports)

/-- The complex matrix representation on Gaussian inputs follows from precisely Sib's
    additivity and common-turn hypotheses. No complex-linearity premise is needed. -/
theorem represents (f : Num4 → Num4) (add : ∀ p q, f (nadd p q) = nadd (f p) (f q))
    (turn : ∀ q, f (iTurn q) = iTurn (f q)) (q : Num4) :
    ports (f q) = matrixOf f *ᵥ ports q := by
  have repr := APFSib.NextAxisForm.an_additive_map_that_goes_with_the_quarter_turn_is_an_operation_on_a_way f add turn q
  change f q = opOn (f first) (f second) q at repr
  rw [repr]
  funext r
  fin_cases r <;> apply Complex.ext <;>
    simp [ports, matrixOf, Matrix.mulVec, dotProduct, Fin.sum_univ_two, opOn, nadd, cmul,
      Complex.mul_re, Complex.mul_im] <;> ring

private theorem portZero (q : Num4) : ports q 1 = 0 ↔ q.y = 0 ∧ q.z = 0 := by
  simp [ports, Complex.ext_iff, Complex.mul_re, Complex.mul_im]

private theorem partZero (q : Num4) :
    partOn false q = ⟨0, 0, 0, 0⟩ ↔ ports q 1 = 0 := by
  rw [portZero]
  constructor
  · intro h
    exact ⟨congrArg Num4.y h, congrArg Num4.z h⟩
  · rintro ⟨hy,hz⟩
    simp [partOn, hy, hz]

private theorem nonzeroPorts (q : Num4) :
    SideOpen true q ∧ SideOpen false q ↔ ∀ r, ports q r ≠ 0 := by
  have h0 : ports q 0 = 0 ↔ q.r = 0 ∧ q.x = 0 := by
    simp [ports, Complex.ext_iff, Complex.mul_re, Complex.mul_im]
  change (q.r ≠ 0 ∨ q.x ≠ 0) ∧ (q.y ≠ 0 ∨ q.z ≠ 0) ↔ _
  constructor
  · rintro ⟨ha,hb⟩ r
    fin_cases r
    · intro h; obtain ⟨hr,hx⟩ := h0.mp h; simp [hr,hx] at ha
    · intro h; obtain ⟨hy,hz⟩ := (portZero q).mp h; simp [hy,hz] at hb
  · intro h
    have ha := mt h0.mpr (h 0)
    have hb := mt (portZero q).mpr (h 1)
    tauto

/-- Exactly Sib's four unit-heading openness clauses, expressed using the alternative
    allowed ring knocks at a common occupied memory. The matrix values are predictions. -/
theorem bothOpenIff (f : Num4 → Num4) (m : Seeker.Contact.Memory)
    (hs : ∀ k, held (context89 m k)) :
    (SideOpen true (f ⟨1,0,0,0⟩) ∧ SideOpen false (f ⟨1,0,0,0⟩) ∧
     SideOpen true (f ⟨0,0,1,0⟩) ∧ SideOpen false (f ⟨0,0,1,0⟩)) ↔
      ∀ k r, (matrixOf f *ᵥ reading (Knock132.afterMem k m)) r ≠
             (matrixOf f *ᵥ reading m) r := by
  have h0 := RingResponse138.openIffBothChange (matrixOf f) m 0 (hs 0)
  have h1 := RingResponse138.openIffBothChange (matrixOf f) m 1 (hs 1)
  constructor
  · rintro ⟨a,b,c,d⟩ k
    fin_cases k
    · exact h0.mp ((nonzeroPorts _).mp ⟨a,b⟩)
    · exact h1.mp ((nonzeroPorts _).mp ⟨c,d⟩)
  · intro h
    obtain ⟨a,b⟩ := (nonzeroPorts (f first)).mpr (h0.mpr (h 0))
    exact ⟨a,b,(nonzeroPorts (f second)).mpr (h1.mpr (h 1))⟩

/-- Exactly Sib's threefold first-heading clause, equivalent to the absence of a response
    at the second port under the first-ring knock. A physical application still has to
    identify the candidate at each reached cut of the same native history. -/
theorem returnIff (f : Num4 → Num4) (add : ∀ p q, f (nadd p q) = nadd (f p) (f q))
    (turn : ∀ q, f (iTurn q) = iTurn (f q)) (m : Seeker.Contact.Memory)
    (h : held (context89 m 0)) :
    partOn false (f (f (f ⟨1,0,0,0⟩))) = ⟨0,0,0,0⟩ ↔
      ((matrixOf f ^ 3) *ᵥ reading (Knock132.afterMem 0 m)) 1 =
      ((matrixOf f ^ 3) *ᵥ reading m) 1 := by
  have unit : ports first = Pi.single 0 1 := by
    funext k; fin_cases k <;> simp [ports, first]
  rw [partZero, ← RingResponse138.threeStepIff _ m h]
  change ports (f (f (f first))) 1 = 0 ↔ _
  rw [represents f add turn, represents f add turn, represents f add turn, unit]
  simp only [Matrix.mulVec_mulVec, pow_succ', pow_zero, mul_one]

/-- Sib's existing classification with its opening and return hypotheses replaced by the
    populated-branch comparisons. The premises describe computed responses at those
    inputs. No physical acquisition of the responses is asserted here. -/
theorem classifiedFromComparisons (f : Num4 → Num4)
    (add : ∀ p q, f (nadd p q) = nadd (f p) (f q))
    (turn : ∀ q, f (iTurn q) = iTurn (f q)) (size : ∀ q, weight (f q) = 2 * weight q)
    (m : Seeker.Contact.Memory) (heldAt : ∀ k, held (context89 m k))
    (openAt : ∀ k r, (matrixOf f *ᵥ reading (Knock132.afterMem k m)) r ≠
                         (matrixOf f *ᵥ reading m) r)
    (returnAt : ((matrixOf f ^ 3) *ᵥ reading (Knock132.afterMem 0 m)) 1 =
                  ((matrixOf f ^ 3) *ᵥ reading m) 1) :
    ∃ c1 c2 d1 d2 : ℤ, ∃ s : Bool, c1 ^ 2 + c2 ^ 2 = 1 ∧ d1 ^ 2 + d2 ^ 2 = 1 ∧
      ∀ q, f q = cmul c1 c2 (opOn ⟨1,0,0,0⟩ ⟨0,0,d1,d2⟩
        (APFPaper6.MarkWorld.relay (opOn ⟨1,0,0,0⟩ ⟨0,0,d1,-d2⟩
          (if s then q else ⟨q.r,q.x,-q.y,-q.z⟩)))) :=
  APFSib.NextAxisForm.an_additive_map_that_goes_with_the_quarter_turn_doubles_the_weight_opens_both_sides_and_comes_back_in_three_is_the_turn_to_the_next_axis_up_to_three_freedoms
    f add turn size ((bothOpenIff f m heldAt).mpr openAt)
    ((returnIff f add turn m (heldAt 0)).mpr returnAt)

end Seeker.AxisTest138
