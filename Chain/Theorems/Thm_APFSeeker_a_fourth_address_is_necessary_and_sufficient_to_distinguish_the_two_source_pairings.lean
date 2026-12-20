/-
APF Foundation Ledger — private research, Seeker 240
name: APFSeeker_a_fourth_address_is_necessary_and_sufficient_to_distinguish_the_two_source_pairings
title: Every whole paid future agrees exactly below the four address threshold
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, original grid, Homes223 and Relative225.
statement: Every whole paid future agrees exactly below the four address threshold. The native ticks and the detector offers are the specified continuations.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_every_continuation_on_the_original_three_keys_admits_the_reflected_start_exactly_as_often
import Theorems.Thm_APFSeeker_one_fresh_joint_entry_reads_the_relative_sign_with_a_four_address_history

set_option autoImplicit false

namespace Seeker.Fork240

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond)
open APFMark.Inside (twoModulators)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.Price086 (bill86)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut)

theorem sameOld (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (i : Bool)
    {g : Ctx} (w : Word Fr gTwo g) (cost : charge w ⊆ keys) :
    (∃ z, Executes step w (ready (cross i i)) z) ↔
    ∃ z, Executes step w (ready (cross i (!i))) z := by
  obtain ⟨f,b,m⟩ := sameFieldInputs C hc hr i i
  obtain ⟨f',b',m'⟩ := sameFieldInputs C hc hr i (!i)
  apply oldOnly w _ _ cost (b.trans b'.symm) (m.trans m'.symm)
  change reflect 0 (ready (cross i i)).1.2 = (ready (cross i (!i))).1.2
  rw [f,f',if_pos rfl,if_neg (show i ≠ !i by cases i <;> decide)]
  exact launchFlip

/-- The prefix is charged inside both observations. -/
theorem sharp (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (i : Bool) :
    (∀ {g : Ctx} (u : Word Fr gTwo g),
      InClass C gTwo (start i) ⟨g,Coupling.trial.append u⟩ ↔
      InClass C gTwo (cross i (!i)) ⟨g,Coupling.trial.append u⟩) ↔ cap C gTwo < 4 := by
  rw [← originalFactor]
  constructor
  · intro h
    by_contra! fit
    let u := (hops.append probe).append close
    have eq : Coupling.trial.append u = readout := by
      simp only [readout,launch,u,Word.append_assoc]
    have sep := h u
    rw [eq,singleGate C hc hr,singleGate C hc hr] at sep
    exact (sep.mpr ⟨by cases i <;> decide,fit⟩).1 rfl
  · intro small g u
    have a := (runProducts C hc hr i i).2.2.1
    have b := (runProducts C hc hr i (!i)).2.2.1
    rw [Close124.fitsAfter C _ a,Close124.fitsAfter C _ b]
    apply and_congr_left
    intro fits
    have size : ((charge (Coupling.trial.append u)).card : NNReal) < 4 := by
      rw [charge_append]
      exact lt_of_le_of_lt fits small
    have n : (charge (Coupling.trial.append u)).card < 4 := by exact_mod_cast size
    exact sameOld C hc hr i u ((Before117.paidKeys _ _ Coupling.cost.2.1).mp (by omega))

end Seeker.Fork240
