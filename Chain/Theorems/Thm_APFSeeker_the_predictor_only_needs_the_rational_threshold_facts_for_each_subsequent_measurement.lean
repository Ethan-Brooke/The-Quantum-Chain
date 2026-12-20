/-
APF Foundation Ledger — private research, Seeker 312
name: APFSeeker_the_predictor_only_needs_the_rational_threshold_facts_for_each_subsequent_measurement
title: Rational threshold facts suffice on full B01 objects and paid offers suffice on charged histories
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, master 35114ec.
statement: Rational threshold facts suffice on full B01 objects and paid offers suffice on charged histories. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_equal_remaining_profiles_on_one_served_grid_give_the_same_full_object_and_every_physical_reading
import Theorems.Thm_APFSeeker_even_all_positive_effect_tests_can_leave_two_different_normalized_probability_laws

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


/-- All rational thresholds, including negative ones to distinguish an unavailable
experiment from an available zero. -/
theorem cuts {x y : Option ℝ}
    (h : ∀ c : ℚ, (∃ a, x = some a ∧ (c : ℝ) < a) ↔
      ∃ b, y = some b ∧ (c : ℝ) < b) : x = y := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some b =>
      obtain ⟨c,lt⟩ := exists_rat_lt b
      obtain ⟨_,bad,_⟩ := (h c).mpr ⟨b,rfl,lt⟩
      cases bad
  | some a =>
    cases y with
    | none =>
      obtain ⟨c,lt⟩ := exists_rat_lt a
      obtain ⟨_,bad,_⟩ := (h c).mp ⟨a,rfl,lt⟩
      cases bad
    | some b =>
      rcases lt_trichotomy a b with ab | eq | ba
      · obtain ⟨c,ac,cb⟩ := exists_rat_btwn ab
        obtain ⟨d,e,cd⟩ := (h c).mpr ⟨b,rfl,cb⟩
        exact False.elim (ac.not_ge (le_of_lt ((Option.some.inj e).symm ▸ cd)))
      · exact congrArg some eq
      · obtain ⟨c,bc,ca⟩ := exists_rat_btwn ba
        obtain ⟨d,e,cd⟩ := (h c).mp ⟨a,rfl,ca⟩
        exact False.elim (bc.not_ge (le_of_lt ((Option.some.inj e).symm ▸ cd)))

theorem thresholdFacts {X P F R O A Q : Type} {profile : X → P → Prop}
    {truth : F → X → Prop} {readout : R → X → Prop}
    {result : O → X → Prop} {admission : A → X → Prop}
    (h : APF_B01_DeclaredInput profile truth readout result admission)
    (law : X → Q → Option ℝ)
    (facts : ∀ q (c : ℚ), ∃ f, ∀ x,
      truth f x ↔ ∃ a, law x q = some a ∧ (c : ℝ) < a)
    {x y : X} (e : profile x = profile y) : law x = law y := by
  funext q
  apply cuts
  intro c
  obtain ⟨f,hf⟩ := facts q c
  exact (hf x).symm.trans (((APFB01.descends_iff_respects profile (truth f)).mp
    (h.1 f) x y e).trans (hf y))

/-- Any chosen domain of actual histories. A threshold may be witnessed by any
of a fixed set of offers. Admission is always for the entire original word. -/
theorem thresholdOffers {H Q : Type} (C : NNReal) (startAt : H → Room)
    (doneWord : H → Word Fr gTwo gTwo) (law : H → Q → Option ℝ)
    (realized : ∀ q (c : ℚ), ∃ offers : Set (WordFrom Fr gTwo), ∀ h,
      (∃ a, law h q = some a ∧ (c : ℝ) < a) ↔
        ∃ u ∈ offers, remaining C (startAt h) (doneWord h) u)
    {i j : H} (same : remaining C (startAt i) (doneWord i) =
      remaining C (startAt j) (doneWord j)) : law i = law j := by
  funext q
  apply cuts
  intro c
  obtain ⟨offers,h⟩ := realized q c
  exact (h i).trans (by rw [same]; exact (h j).symm)

end Seeker.Prediction312
