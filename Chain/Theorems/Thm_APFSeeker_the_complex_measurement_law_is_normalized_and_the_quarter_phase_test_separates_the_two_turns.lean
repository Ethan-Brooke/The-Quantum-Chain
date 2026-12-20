/-
APF Foundation Ledger — private research, Seeker 312
name: APFSeeker_the_complex_measurement_law_is_normalized_and_the_quarter_phase_test_separates_the_two_turns
title: Finite complex measurements are normalized and the two turns have opposite probabilities for a single projection
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, master 35114ec.
statement: Finite complex measurements are normalized and the two turns have opposite probabilities for a single projection. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_two_handed_test_is_a_projection_and_reached_profiles_fix_every_complex_effect_after_a_common_return

set_option autoImplicit false

namespace Seeker.Prediction312
open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)

open APFSib.JointSheets Seeker.Knock132

open Seeker.Sheet222
open Seeker.Self232
open Seeker.Keep233
open Seeker.Families090 (cellTest90 cellTestRuns90 cellTestKeys90)

open Seeker.Reuse116 (remaining)
open APFSib.OriginalResidual (residual one_residual_stays_one_after_any_further_word)
open APFSib.TheFarEndOnTallies APFSib.K2OnTallies APFOccupant.RingWordsSpread Matrix
open APFSib.K2Readout (state)
open APFOccupant.RingWords (toCN)
open scoped ComplexOrder

theorem distribution (s : Room) {k : ℕ} (E : Fin k → Matrix (Fin 2) (Fin 2) ℂ)
    (pos : ∀ i, (E i).PosSemidef) (total : ∑ i, E i = 1) :
    (∀ i, 0 ≤ chance s (E i)) ∧ ∑ i, chance s (E i) = 1 := by
  unfold chance
  rw [mass]
  constructor
  · intro i
    exact div_nonneg (((APFSib.K2Readout.states_determine_the_order _).mp
      (pos i)).2 _) (by norm_num)
  · simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← map_sum, total, mass]
    norm_num

theorem evaluate (s : Room) :
    chance s phaseTest = (readZ (num s.2) table : ℝ) / 8 := by
  have eq : (readZ (num s.2) table : ℝ) =
      state (toCN (num s.2)) (table.map GaussianInt.toComplex) := readZ_cast _ _
  rw [chance,mass,phaseTest,map_smul,smul_eq_mul,← eq]
  ring

theorem afterSigns (s : Room) (heldS : ∀ i, held (context89 s.2 i))
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) :
    chance s phaseTest = 1/2 ∧ chance (after 0 s) phaseTest = 1 ∧
      chance (after 1 s) phaseTest = 0 := by
  have rep (t : Room) : num t.2 =
      ![⟨APFMark.Inside.signZ (signAt t 0).1,APFMark.Inside.signZ (signAt t 0).2⟩,
        ⟨APFMark.Inside.signZ (signAt t 1).1,APFMark.Inside.signZ (signAt t 1).2⟩] := by
    funext k
    fin_cases k
    · exact parts t.2 0
    · exact parts t.2 1
  have vals : readZ (num s.2) table = 4 ∧
      readZ (num (after 0 s).2) table = 8 ∧ readZ (num (after 1 s).2) table = 0 := by
    rw [rep s,rep (after 0 s),rep (after 1 s),signTurn s heldS 0,signTurn s heldS 1,
      signOther s 0 1 (by decide),signOther s 1 0 (by decide),l,r]
    decide +kernel
  rw [evaluate,evaluate,evaluate,vals.1,vals.2.1,vals.2.2]
  norm_num

end Seeker.Prediction312
