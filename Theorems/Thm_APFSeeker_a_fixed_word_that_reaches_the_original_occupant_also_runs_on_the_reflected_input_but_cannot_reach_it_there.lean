/-
APF Foundation Ledger — private research, Seeker 241
name: APFSeeker_a_fixed_word_that_reaches_the_original_occupant_also_runs_on_the_reflected_input_but_cannot_reach_it_there
title: Every fixed word landing at the original occupant runs on the reflected input and misses that occupant
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, FirstPairRecord, Homes223 and Seeker 240.
statement: Every fixed word landing at the original occupant runs on the reflected input and misses that occupant. The world and its designated carrier are supplied.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_writer_reaches_the_designated_occupant_exactly_for_a_live_opposed_source
import Theorems.Thm_APFSeeker_the_reflection_of_the_first_factor_survives_every_word_using_the_original_keys
import Theorems.Thm_APFSeeker_every_representative_of_the_original_occupant_has_a_live_opposed_projection_at_home

set_option autoImplicit false

namespace Seeker.Source241

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ gainPair)
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut zeroGain)
open Seeker.Fork240

open Seeker.Before117 (spin mirror)
open APFPaper6.TwoWaysGrid (swapJ)

theorem exclusive (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (s t : Room)
    (rot : reflect 0 s.1.2 = t.1.2)
    (hitTarget : Return.cls C s = (alignTwo C hr site).carrier) :
    Return.cls C t ≠ (alignTwo C hr site).carrier := by
  intro againTarget
  obtain ⟨a,b⟩ := homeCondition C hc hr s hitTarget
  have x := (homeCondition C hc hr t againTarget).1
  rw [← rot] at x
  have m : mirror site = site := rfl
  simp [opposed,reflect,m,spin,swapJ] at x
  unfold opposed at a
  simp [gainPair,zeroJ] at b
  omega

/-- No resource bound is assumed on the proposed word. Reaching the class supplies the bound. -/
theorem fixedWord (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (w : Word Fr gTwo gTwo) (x y s : Room) (book : x.1.1 = y.1.1) (marks : x.2 = y.2)
    (rot : reflect 0 x.1.2 = y.1.2) (run : Executes step w x s)
    (eq : Return.cls C s = (alignTwo C hr site).carrier) :
    charge w ⊆ keys ∧ InClass C gTwo x ⟨gTwo,w⟩ ∧ InClass C gTwo y ⟨gTwo,w⟩ ∧
    ∀ t, Executes step w y t → Return.cls C t ≠ (alignTwo C hr site).carrier := by
  have cost := noExtra C hc hr w run eq
  have yes := (oldOnly w x y cost book marks rot).mp ⟨s,run⟩
  have fit : calibration gTwo (charge w) ≤ cap C gTwo := by
    apply le_trans _ (capacity C hc)
    rw [← basic]
    change ((charge w).card : NNReal) ≤ (keys.card : NNReal)
    exact_mod_cast Finset.card_le_card cost
  exact ⟨cost,⟨⟨s,run⟩,fit⟩,⟨yes,fit⟩,
    fun t e => exclusive C hc hr s t (carry w cost rot run e) eq⟩

theorem noCommonPreparation (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (i : Bool) (w : Word Fr gTwo gTwo) (s : Room)
    (e : Executes step w (start i) s) (eq : Return.cls C s = (alignTwo C hr site).carrier) :
    charge w ⊆ keys ∧ InClass C gTwo (cross (!i) i) ⟨gTwo,w⟩ ∧
    ∀ t, Executes step w (cross (!i) i) t →
      Return.cls C t ≠ (alignTwo C hr site).carrier := by
  rw [← originalFactor] at e
  obtain ⟨cost,_,other,miss⟩ := fixedWord C hc hr w (cross i i) (cross (!i) i) s
    rfl rfl (inputFlip i i) e eq
  exact ⟨cost,other,miss⟩

end Seeker.Source241
