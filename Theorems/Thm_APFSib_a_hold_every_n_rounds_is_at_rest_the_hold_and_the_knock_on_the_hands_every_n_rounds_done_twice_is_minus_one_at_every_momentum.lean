/-
APF Foundation Ledger — theorem node (Sib, 2026-12-16; research, record 196)
name: APFSib_a_hold_every_n_rounds_is_at_rest_the_hold_and_the_knock_on_the_hands_every_n_rounds_done_twice_is_minus_one_at_every_momentum
title: A hold every n rounds is, at rest, the hold; and the knock on the hands every n rounds, done twice, is minus
 one at every momentum
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to this seat, 2026-12-16 08:24 Pacific: "Yes", to "Shall I build the Dirac end's coupling from
 holds at a share of places and test it against the 20 November lead?". Used: the walk's maps as matrices, the
 round and its reverse, and the Dirac round (rows 1655 to 1657: APFOne.DiracWalk), with row 1656's theorems that
 the round reversed undoes the round and the round undoes the round reversed.
status: RESEARCH, record 196. Not of record.
statement: in words. Two hands: the first by the round, the second by the round reversed.
 1. At rest the round and the round reversed are each nothing done.
 2. So at rest a hold laid on every place once every n rounds is the hold alone: the rest turn over the n rounds is
    the hold's own.
 3. The Dirac round at a mass angle of a quarter turn is the knock on the hands, i times the exchange of the two
    hands, with no motion.
 4. The knock on the hands laid on every place once every n rounds, at any momentum: two such cycles are minus one.
    So the cycle turns every momentum by the same quarter turn, plus or minus; no momentum turns otherwise than
    rest. A flat band: the knock thinned in time goes nowhere.
note: What it means. Record 123 reads the joining hold as the knock. Thinned in time, as here, the knock gives no
 motion at any n (4). Thinned in space, at one place in L cubed with L odd, the script in this packet finds a light
 band whose rest turn per round tends to 2 tan(theta/2) times the share (twice the share for the knock) and whose
 speed tends to one: holds at a share of places give a Dirac mass, and the knock is such a hold. That limit is by
 script and by hand, not typed. WHAT IT DOES NOT SHOW. That the knock is the only hold; anything about holds at a
 share of places in space; the script's numbers. No lane. No claim that the transfer is forced, that the carrier
 gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Theorems.Thm_APFOne_the_Dirac_round_is_unitary_a_mass_coupling_forces_the_second_hand_to_be_the_first_reversed_and_the_Dirac_Hamiltonian_squared_is_momentum_squared_plus_mass_squared

set_option autoImplicit false

open APFOne.DiracWalk Matrix

namespace APFSib.HoldsInTime

/-- 1. **At rest the round and the round reversed are each nothing done.** -/
theorem at_rest_the_round_and_the_round_reversed_are_nothing_done :
    roundM (0, 0, 0) = 1 ∧ roundBackM (0, 0, 0) = 1 := by
  simp [roundM, roundBackM, stepM]

/-- 2. **At rest a hold every n rounds is the hold alone.** -/
theorem at_rest_a_hold_on_every_place_once_every_n_rounds_is_the_hold (H : M4) (n : ℕ) :
    H * fromBlocks (roundM (0, 0, 0) ^ n) 0 0 (roundBackM (0, 0, 0) ^ n) = H := by
  obtain ⟨h1, h2⟩ := at_rest_the_round_and_the_round_reversed_are_nothing_done
  rw [h1, h2, one_pow, fromBlocks_one, mul_one]

/-- 3. **The Dirac round at a mass angle of a quarter turn is the knock on the hands**, with no motion. -/
theorem the_Dirac_round_at_a_quarter_turn_of_mass_angle_is_the_knock_on_the_hands (μ : ℝ) (k : ℝ × ℝ × ℝ) (s : ℂ)
    (h : s * (μ : ℂ) = (Real.pi : ℂ) / 2) :
    diracRound μ k s = fromBlocks 0 (Complex.I • (1 : M2)) (Complex.I • (1 : M2)) 0 := by
  simp only [diracRound, h, Complex.cos_pi_div_two, Complex.sin_pi_div_two, zero_smul, mul_one]

/-- 4. **The knock on the hands every n rounds, done twice, is minus one at every momentum.** -/
theorem the_knock_on_the_hands_every_n_rounds_done_twice_is_minus_one_at_every_momentum
    (κ : ℂ × ℂ × ℂ) (n : ℕ) :
    (fromBlocks 0 (Complex.I • (1 : M2)) (Complex.I • (1 : M2)) 0 *
        fromBlocks (roundM κ ^ n) 0 0 (roundBackM κ ^ n)) *
      (fromBlocks 0 (Complex.I • (1 : M2)) (Complex.I • (1 : M2)) 0 *
        fromBlocks (roundM κ ^ n) 0 0 (roundBackM κ ^ n)) = -1 := by
  have hc : Commute (roundBackM κ) (roundM κ) := by
    unfold Commute SemiconjBy
    rw [the_round_reversed_undoes_the_round, the_round_undoes_the_round_reversed]
  have h1 : roundBackM κ ^ n * roundM κ ^ n = 1 := by
    rw [← hc.mul_pow, the_round_reversed_undoes_the_round, one_pow]
  have h2 : roundM κ ^ n * roundBackM κ ^ n = 1 := by
    rw [← hc.symm.mul_pow, the_round_undoes_the_round_reversed, one_pow]
  rw [fromBlocks_multiply, fromBlocks_multiply]
  simp only [zero_mul, mul_zero, add_zero, zero_add, smul_mul_assoc, one_mul, mul_smul_comm, smul_smul,
    Complex.I_mul_I, neg_one_smul]
  rw [h1, h2, smul_zero, ← fromBlocks_one, fromBlocks_neg, neg_zero]

end APFSib.HoldsInTime
