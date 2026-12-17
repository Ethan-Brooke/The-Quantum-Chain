/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-15, pass 759; research, record 196)
name: APFOne_only_the_ratio_of_spacing_to_round_enters_the_limit_it_is_the_Weyl_speed_and_a_common_rescaling_of_lengths_and_times_changes_nothing
title: Only the ratio of spacing to round enters the limit; it is the Weyl speed; and a common rescaling of lengths
 and times changes nothing
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-15 15:55 Pacific: "Derive the final two readings". Reading one of pass 758
 (rows 1649 to 1651): that the grid's spacing and a round are physical lengths and times. Used: pass 758's limit and
 Weyl equation; this pass's ray limit.
status: PROVED for the grid's tick with no links, on complex fields; research rows under record 196. No claim beyond
 the statement.
statement: (1) A real multiple of a momentum is that multiple of its quaternion. (2) The Weyl evolution at c times k
 through time t is the evolution at k through time c t. (3) **With grid spacing c t over n and n rounds over time t,
 so that a round lasts t over n, the rays tend to the ray of the Weyl evolution at momentum c k.** (4) The
 Hamiltonian at c k is c times the Hamiltonian at k; (5) the Hamiltonian applied twice is the squared length of k:
 its frequencies are plus and minus the length. (6) **So the limit solves i dψ/dt = c H ψ: a Weyl field of speed c,
 the ratio of spacing to round.** (7) **A common rescaling of lengths and times changes nothing:** the Weyl
 evolution at lam times k through time t over lam is the evolution at k through t. (8) A round of the complex walk
 at a place reads the field at eight places only, one step along each axis: its light cone.
note: What it means. The limit sees the grid's spacing and a round's duration only through their ratio (3), and that
 ratio is the speed of the Weyl field it gives (5, 6). The limit has no length of its own: lengths and times rescaled
 together change nothing (7), as for any massless field. So of the reading "the spacing and a round are physical
 lengths and times" what is physical is derived, the ratio, a speed; what is left is a choice of units, the size of
 the spacing, which this walk has nothing to fix (no mass, no coupling) and which its limit cannot see. Naming that
 speed the speed of light is the meaning of a massless field's speed, not a further step. The walk's own light cone
 is one step per axis per round (8; pass 754, row 1642, on whole numbers). WHAT IT DOES NOT SHOW. A length in
 metres; links; makings; any count or weight read as a probability. No lane. No claim that the transfer is forced,
 that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Theorems.Thm_APFOne_the_eighth_turn_is_idle_a_round_multiplies_every_fields_weight_by_eight_and_the_rays_of_n_rounds_tend_to_the_Weyl_ray_with_nothing_divided
set_option autoImplicit false

open APFOne.WeylStep APFPaper6.TurnRule3 APFPaper6.MarkGrid
open scoped Quaternion

namespace APFOne.WeylLimit

/-- 1. A real multiple of a momentum is that multiple of its quaternion. -/
theorem a_real_multiple_of_a_momentum_is_that_multiple_of_its_quaternion (c : ℝ) (k : ℝ × ℝ × ℝ) :
    qMom (c • k) = c • qMom k := by
  apply Quaternion.ext <;> simp

/-- 2. The Weyl evolution at c times k through time t is the evolution at k through time c t. -/
theorem the_Weyl_evolution_at_c_k_through_t_is_at_k_through_c_t (c : ℝ) (k : ℝ × ℝ × ℝ) (t : ℝ) :
    weylEvol (c • k) t = weylEvol k (c * t) := by
  simp only [weylEvol, a_real_multiple_of_a_momentum_is_that_multiple_of_its_quaternion, smul_smul, mul_comm t c]

/-- 3. **With spacing c t over n and n rounds over time t, the rays tend to the ray of the Weyl evolution at c k.** -/
theorem with_spacing_c_t_over_n_and_n_rounds_over_time_t_the_rays_tend_to_the_Weyl_ray_at_c_k (c : ℝ)
    (k : ℝ × ℝ × ℝ) (t : ℝ) (v : C2) (hv : v ≠ 0) :
    Filter.Tendsto (fun n : ℕ => rayOf ((symb (toCk (((c * t) / n) • k)))^[n] v)) Filter.atTop
      (nhds (rayOf (act (weylEvol (c • k) t) v))) := by
  rw [the_Weyl_evolution_at_c_k_through_t_is_at_k_through_c_t]
  exact the_rays_of_n_rounds_tend_to_the_ray_of_the_Weyl_evolution_with_nothing_divided k (c * t) v hv

/-- 4. The Hamiltonian at c times k is c times the Hamiltonian at k. -/
theorem the_Hamiltonian_at_c_k_is_c_times_the_Hamiltonian_at_k (c : ℝ) (k : ℝ × ℝ × ℝ) (w : C2) :
    weylH (c • k) w = ((c : ℂ) * (weylH k w).1, (c : ℂ) * (weylH k w).2) := by
  simp only [weylH, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.ofReal_mul, Prod.mk.injEq]
  constructor <;> ring

/-- 5. **The Hamiltonian applied twice is the squared length of the momentum:** its frequencies are plus and minus
the length. -/
theorem the_Hamiltonian_applied_twice_is_the_squared_length_of_the_momentum (k : ℝ × ℝ × ℝ) (w : C2) :
    weylH k (weylH k w) = (((k.1 ^ 2 + k.2.1 ^ 2 + k.2.2 ^ 2 : ℝ) : ℂ) * w.1,
      ((k.1 ^ 2 + k.2.1 ^ 2 + k.2.2 ^ 2 : ℝ) : ℂ) * w.2) := by
  obtain ⟨a, b⟩ := w
  simp only [weylH, cGx, cGy, cGz, Prod.mk.injEq]
  push_cast
  constructor <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

/-- 6. **The limit at speed c solves i dψ/dt = c H ψ:** its slope in time is minus i times c times the Hamiltonian
at k. -/
theorem the_limit_at_speed_c_solves_the_Weyl_equation_with_speed_c (c : ℝ) (k : ℝ × ℝ × ℝ) (v : C2) (t : ℝ) :
    HasDerivAt (fun s : ℝ => act (weylEvol (c • k) s) v)
      (-Complex.I * ((c : ℂ) * (weylH k (act (weylEvol (c • k) t) v)).1),
        -Complex.I * ((c : ℂ) * (weylH k (act (weylEvol (c • k) t) v)).2)) t := by
  have h := the_Weyl_evolution_solves_the_Weyl_equation (c • k) v t
  rw [the_Hamiltonian_at_c_k_is_c_times_the_Hamiltonian_at_k] at h
  exact h

/-- 7. **A common rescaling of lengths and times changes nothing:** the Weyl evolution at lam times k through time
t over lam is the evolution at k through time t. -/
theorem a_common_rescaling_of_lengths_and_times_changes_nothing (lam : ℝ) (hl : lam ≠ 0) (k : ℝ × ℝ × ℝ) (t : ℝ) :
    weylEvol (lam • k) (t / lam) = weylEvol k t := by
  rw [the_Weyl_evolution_at_c_k_through_t_is_at_k_through_c_t, mul_div_cancel₀ t hl]

/-- 8. **A round of the complex walk at a place reads the field at eight places only**, one step along each axis. -/
theorem a_round_of_the_complex_walk_reads_eight_places (ψ : V3 → C2) (P : V3)
    (h1 : ψ (behind 1 (behind 2 (behind 0 P))) = 0) (h2 : ψ (ahead 1 (behind 2 (behind 0 P))) = 0)
    (h3 : ψ (behind 1 (ahead 2 (behind 0 P))) = 0) (h4 : ψ (ahead 1 (ahead 2 (behind 0 P))) = 0)
    (h5 : ψ (behind 1 (behind 2 (ahead 0 P))) = 0) (h6 : ψ (ahead 1 (behind 2 (ahead 0 P))) = 0)
    (h7 : ψ (behind 1 (ahead 2 (ahead 0 P))) = 0) (h8 : ψ (ahead 1 (ahead 2 (ahead 0 P))) = 0) :
    cRound ψ P = 0 := by
  simp only [cRound, cTick, h1, h2, h3, h4, h5, h6, h7, h8]
  simp [cRelay]

end APFOne.WeylLimit
