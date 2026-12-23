/-
name: APFSib_every_change_of_the_fragment_is_a_channel_acting_on_the_states_matrices
title: Every change of the fragment is a channel acting on the states' matrices
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the closing theorem on the rebuilt occupant, Closet d8a13b846, 22 December 2026, on the author's word to him of 15:37, "It's discharged what's next";
 research, carried under record 196. Definitions are placed apart from theorems, in layers. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 every_change_is_a_channel: each change acts on the states' matrices by finitely many matrices whose squares sum to the unit.
note: The six items are those of Paper 5, Supplement v7.33, lines 2742 to 2795. This is item (vi) for changes. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFSib_TheFragmentInTheTargetsWordsItsSoundRepresentationByMatricesAndItsChangesAsProcesses
import Theorems.Thm_APFSib_the_share_of_whole_bills_that_an_event_returns_on_families_kept_apart_is_a_trace_and_the_bills_say_which_events_are_questions_and_which_are_changes
import Theorems.Thm_APFSib_K5_on_the_rebuilt_occupant_its_four_clauses_together_for_every_event_of_the_fragment_on_a_member_beside_a_reference_of_the_occupants_own_rings
import Definitions.Def_APFSib_StatesAsFamiliesKeptApartTheShareOfWholeBillsAndQuestionsQuestionsAskedTogetherAndChangesSaidInBills
import Definitions.Def_APFSib_OneEventAfterAnother

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder Kronecker

variable {m n : ℕ}

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

/-- **5. Item (vi).** Every change acts through matrices whose squares sum to the unit. -/
theorem every_change_is_a_channel : APFTarget.ProcessRep (sound eps heps T hT) (changes eps heps T hT) := by
  intro p
  have h1 := (the_bills_say eps heps T hT p.N p.L p.hN p.hL p.E).2.1 p.all
  have c0 : (0 : ℝ) < p.N * p.L ^ 2 := by have := p.hN; have := p.hL; positivity
  let s : ℝ := (Real.sqrt (p.N * p.L ^ 2))⁻¹
  have ss : (s : ℂ) * s = ((1 / (p.N * p.L ^ 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1; simp only [s]; rw [← mul_inv, Real.mul_self_sqrt c0.le, one_div]
  refine ⟨p.E.length, fun i => (s : ℂ) • runNum p.E[i], ?_, fun F => ?_⟩
  · have : ∀ i : Fin p.E.length, APFTarget.ct ((s : ℂ) • runNum p.E[i]) * ((s : ℂ) • runNum p.E[i]) =
        ((1 / (p.N * p.L ^ 2) : ℝ) : ℂ) • ((runNum p.E[i])ᴴ * runNum p.E[i]) := fun i => by
      rw [show APFTarget.ct ((s : ℂ) • runNum p.E[i]) = ((s : ℂ) • runNum p.E[i])ᴴ from rfl, conjTranspose_smul, smul_mul_smul_comm,
        Complex.star_def, Complex.conj_ofReal, ss]
    refine (Finset.sum_congr rfl fun i _ => this i).trans ?_
    rw [← Finset.smul_sum, show (∑ i : Fin p.E.length, (runNum p.E[i])ᴴ * runNum p.E[i]) = (p.E.map fun S => (runNum S)ᴴ * runNum S).sum from
      Fin.sum_univ_fun_getElem p.E fun S => (runNum S)ᴴ * runNum S]
    exact h1
  · show rho (endsKept p.E F.1) = _
    have : ∀ i : Fin p.E.length, ((s : ℂ) • runNum p.E[i]) * rho F.1 * APFTarget.ct ((s : ℂ) • runNum p.E[i]) =
        ((1 / (p.N * p.L ^ 2) : ℝ) : ℂ) • (runNum p.E[i] * rho F.1 * (runNum p.E[i])ᴴ) := fun i => by
      rw [show APFTarget.ct ((s : ℂ) • runNum p.E[i]) = ((s : ℂ) • runNum p.E[i])ᴴ from rfl, conjTranspose_smul, smul_mul_assoc,
        smul_mul_smul_comm, Complex.star_def, Complex.conj_ofReal, ss]
    rw [(a_change_carries_states_on p.N p.L p.hN p.hL p.E h1 F).2, actOf_apply]
    refine Eq.trans ?_ (Finset.sum_congr rfl fun i _ => this i).symm
    rw [← Finset.smul_sum]
    congr 1
    exact (Fin.sum_univ_fun_getElem p.E fun S => runNum S * rho F.1 * (runNum S)ᴴ).symm

end APFSib.ClosingOnTheOccupant
