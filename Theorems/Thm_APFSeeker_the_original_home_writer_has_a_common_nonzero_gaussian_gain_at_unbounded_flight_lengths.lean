/-
APF Foundation Ledger — tree candidate, 2026-12-10
name: APFSeeker_the_original_home_writer_has_a_common_nonzero_gaussian_gain_at_unbounded_flight_lengths
title: The original home writer has a common nonzero gain at unbounded flight lengths
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, original whole-word admission, original grid fragments, Sib 325 item 3.
status: On the stated original grid domain and resource account.
statement: At two times each power of five full flights, the native opposed projection applies one nonzero Gaussian gain to both independent home components. Nonvanishing is proved on the actual integer evolution via its chart modulo five.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_spatial_reflection_identifies_the_two_home_diagonals_of_every_original_flight_power
import Theorems.Thm_APFSeeker_reducing_the_original_grid_tick_modulo_five_matches_the_two_laurent_columns
import Theorems.Thm_APFSeeker_the_constant_trace_of_a_two_by_two_flight_stencil_is_unchanged_at_fifth_powers

set_option autoImplicit false
open APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (gainPair onlyAtJ)
open APFOne.CornerScalar (joint)
open APFOne.LoadedInlet (fly)
open APFOne.TicksBeforePair (site)
namespace Seeker.FlightSymbol

/-- The integer recurrence has nonzero native gain at all of the stated times,
because its actual scalar cannot reduce to the recorded nonzero home trace if it vanishes. -/
theorem gainAtCheckpoints (k : ℕ) : gain (2*5^k) ≠ (0,0) := by
  have base : (Matrix.trace (lapMatrix^2)).coeff 0 = 4 := by
    rw [traceAtHome]
    decide +kernel
  have residue : (Matrix.trace (lapMatrix^(2*5^k))).coeff 0 = 4 := by
    rw [pow_mul,primeTrace,base]
  rw [traceAtHome,equalDiagonal] at residue
  intro vanished
  have real := congrArg Prod.fst vanished
  have imag := congrArg Prod.snd vanished
  change ((advance^[2*5^k]) (impulse false) site).r = 0 at real
  change ((advance^[2*5^k]) (impulse false) site).x = 0 at imag
  have inconsistent : (0:K)=4 := by simpa only [hi,lo,exchange,real,imag,Int.cast_zero,mul_zero,add_zero] using residue
  exact (by decide : (0:K)≠4) inconsistent

/-- One and the same nonzero factor acts on every pair of independent opposed amplitudes,
at a sequence of actual flight lengths with no upper bound. -/
theorem unboundedHome (k : ℕ) : ∃ g : ℤ × ℤ, g ≠ (0,0) ∧ ∀ j : Joint2,
    gainPair false (((fly^[2*5^k]) (onlyAtJ site site (gainPair false j))) site site) =
      joint g (gainPair false j) :=
  ⟨gain _,gainAtCheckpoints k,homeDiagonal _⟩

end Seeker.FlightSymbol
