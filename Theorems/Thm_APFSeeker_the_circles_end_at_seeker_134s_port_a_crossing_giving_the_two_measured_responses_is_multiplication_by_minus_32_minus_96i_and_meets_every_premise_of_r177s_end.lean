/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 136
name: APFSeeker_the_circles_end_at_seeker_134s_port_a_crossing_giving_the_two_measured_responses_is_multiplication_by_minus_32_minus_96i_and_meets_every_premise_of_r177s_end
title: The circle's end at Seeker 134's port: a crossing giving the two measured responses is multiplication by -32 - 96i and meets every premise of R 177's end
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 136. Sib, circle at Seeker 134’s port, and the original Seeker 136 packet. Paper 1 and Paper 6.
statement: The circle's end at Seeker 134's port: a crossing giving the two measured responses is multiplication by -32 - 96i and meets every premise of R 177's end.
-/
import Theorems.Thm_APFSib_the_circles_end_needs_only_respect_for_the_common_knock_when_walking_back_is_the_mirror_and_the_sense_or_a_walking_back_that_changes_something_must_stay

set_option autoImplicit false
namespace APFSib.TheCircleAtThePort
open APFOccupant.AnyRings APFOccupant.Crossings APFOriented APFSib.TheKnockRespected

/-- 1. Two additive maps of the Gaussian numbers that agree at q (not nought) and at its quarter turn agree
everywhere: they agree on every multiple of q, so on 128 · z for q = 8 - 8i, and the Gaussian numbers have no
torsion. -/
theorem agree_from_q_and_its_quarter_turn (f g : GaussianInt →+ GaussianInt)
    (h₀ : f ⟨8, -8⟩ = g ⟨8, -8⟩) (h₁ : f ⟨8, 8⟩ = g ⟨8, 8⟩) : f = g := by
  have hm : ∀ w : GaussianInt, f (⟨8, -8⟩ * w) = g (⟨8, -8⟩ * w) := by
    intro w
    have e : (⟨8, -8⟩ : GaussianInt) * w = w.re • (⟨8, -8⟩ : GaussianInt) + w.im • (⟨8, 8⟩ : GaussianInt) := by
      ext <;> simp <;> ring
    rw [e, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul, h₀, h₁]
  refine AddMonoidHom.ext fun z => ?_
  have h128 : f ((128 : ℤ) • z) = g ((128 : ℤ) • z) := by
    have e : (128 : ℤ) • z = (⟨8, -8⟩ : GaussianInt) * (⟨8, 8⟩ * z) := by
      ext <;> simp <;> ring
    rw [e]; exact hm _
  rw [map_zsmul, map_zsmul] at h128
  exact smul_right_injective GaussianInt (by norm_num : (128 : ℤ) ≠ 0) h128

/-- 2. An additive crossing that gives the two responses measured at Seeker 134's port (q = 8 - 8i to
-1024 - 512i, and i q = 8 + 8i to 512 - 1024i) is multiplication by -32 - 96i. -/
theorem the_measured_responses_fix_the_crossing (f : GaussianInt →+ GaussianInt)
    (h : f ⟨8, -8⟩ = ⟨-1024, -512⟩) (ht : f ⟨8, 8⟩ = ⟨512, -1024⟩) :
    f = AddMonoidHom.mulLeft ⟨-32, -96⟩ :=
  agree_from_q_and_its_quarter_turn _ _ (by rw [h]; decide) (by rw [ht]; decide)

/-- 3. **The circle's end at the port.** One link, crossed by any additive map that gives the two measured responses,
carrying the J3 ways (32 on the way 1 - i, 64 on the way -1 - i), walked back by the mirror: every premise of R 177's
circle's end holds, and the turns its runs carry come near every point. -/
theorem the_circles_end_at_the_port (f : GaussianInt →+ GaussianInt)
    (h : f ⟨8, -8⟩ = ⟨-1024, -512⟩) (ht : f ⟨8, 8⟩ = ⟨512, -1024⟩) :
    let carried : WayN 1 → ℤ := fun v => if v = (0, false, true) then 32 else if v = (0, true, true) then 64 else 0
    (∀ z, (f (iG * z)).norm = (f z).norm) ∧ f 1 = numN carried 0 ∧
      DenseRange (fun w : List (Unit × Bool) => turnOf (runNum (fun _ => f) (starRingEnd GaussianInt) w)) := by
  intro carried
  have hf := the_measured_responses_fix_the_crossing f h ht
  have hsize : ∀ z, (f (iG * z)).norm = (f z).norm := by
    intro z; rw [hf, AddMonoidHom.coe_mulLeft, mul_left_comm, Zsqrtd.norm_mul]
    have : (iG : GaussianInt).norm = 1 := by decide
    rw [this, one_mul]
  have hread : f 1 = numN carried 0 := by
    rw [hf, AddMonoidHom.coe_mulLeft, mul_one]; exact the_J3_example_number.symm
  refine ⟨hsize, hread, ?_⟩
  exact the_circles_end_with_the_knock_respected_and_walking_back_the_mirror (fun _ => f) (fun _ => hsize)
    (starRingEnd GaussianInt) ⟨iG, by decide⟩ (fun _ => carried) (fun _ => hread) () the_J3_example_meets_J3

end APFSib.TheCircleAtThePort
