/-
APF Foundation Ledger — theorem node DRAFT (Sib, 2026-12-19; not gated, not reviewed)
name: APFSib_the_predictors_causal_states_are_B01s_physical_states_for_the_word_and_reading_profile_and_on_finitely_many_an_operation_merges_none_exactly_when_it_is_reversible_on_profiles
title: The predictor's causal states are B01's physical states for the word-and-reading profile, and on finitely many
 an operation merges none exactly when it is reversible on profiles
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-19 16:07, "Proceed", after "A a, B a" at 15:54 (see the definitions file). B01's
 first sentence as typed in Def_APF_B01_DeclaredInput: PhysicalState profile is the quotient by equal profiles.
status: theorems on supplied definitions, for any machine. This is the construction of B01's quotient on a chosen
 profile, the word-and-reading one; it is not an instance of the approved B01, whose profile is the original full
 one (Def_APF_B01_DeclaredInput's own note).
statement: in words.
 1. (one_future_exactly_when_one_profile) Two states have one future exactly when their profiles of futures are equal.
 2. (the_causal_states_are_the_physical_states_of_the_profile) The causal states and B01's physical states of the
    profile of futures are the same quotient: an equivalence that takes each state's causal state to its physical
    class.
 3. (an_operation_that_moves_with_every_word_and_reads_through_a_map_respects_futures) An operation that commutes
    with every word and whose reading is a map of the old reading takes one future to one future; if the map is one
    to one it also parts what was parted, so it merges none.
 4. (reversible_on_profiles_merges_none)
 5. (on_finitely_many_futures_merging_none_is_reversal_on_profiles) Where there are finitely many causal states, an
    operation that respects futures merges none exactly when it is reversible on profiles.
note: What it shows: the predictor is B01's quotient in miniature, and on a finite world Call A (a)'s check, no
 merger of futures, and Call B (a)'s reversal on profiles are one condition. The Seeker's 304 (familyIff) is an
 instance at two settled cuts. What it does not show: which profile is the original full one, or which operations a
 world runs. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born
 is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_AProfileOfFuturesAnOperationOnCausalStatesAndWhenItMergesNoneOrIsReversibleOnProfiles
import Definitions.Def_APF_B01_DeclaredInput
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finite.Defs
import Mathlib.Logic.Function.Basic

set_option autoImplicit false

namespace APFSib.Profiles

open APFSib.Predictor

variable {A S O : Type}

/-- 1. One future exactly when one profile. -/
theorem one_future_exactly_when_one_profile (step : A → S → S) (read : S → O) (x y : S) :
    SameFuture step read x y ↔ futureProfile step read x = futureProfile step read y := by
  constructor
  · intro h
    funext p
    simp only [futureProfile, h p.1]
  · intro h w
    have h3 : futureProfile step read x (w, read (run step w x)) := rfl
    rw [h] at h3
    exact (show read (run step w y) = read (run step w x) from h3).symm

/-- 2. The causal states are B01's physical states of the profile of futures: an equivalence that takes each
state's causal state to its physical class. -/
theorem the_causal_states_are_the_physical_states_of_the_profile (step : A → S → S) (read : S → O) :
    ∃ e : CausalState step read ≃ APFB01.PhysicalState (futureProfile step read),
      ∀ x : S, e (Quotient.mk (futureSetoid step read) x) = APFB01.physicalClass (futureProfile step read) x :=
  ⟨Quot.congr (Equiv.refl S) (fun x y => one_future_exactly_when_one_profile step read x y), fun _ => rfl⟩

/-- 3. An operation that moves with every word and reads through a map respects futures, and parts what was parted
when the map is one to one. -/
theorem an_operation_that_moves_with_every_word_and_reads_through_a_map_respects_futures
    (step : A → S → S) (read : S → O) (f : S → S) (g : O → O)
    (hw : ∀ w x, f (run step w x) = run step w (f x)) (hr : ∀ x, read (f x) = g (read x)) :
    RespectsFutures step read f ∧
      (Function.Injective g → ∀ x y, SameFuture step read (f x) (f y) → SameFuture step read x y) := by
  refine ⟨fun x y h w => ?_, fun hg x y h w => ?_⟩
  · rw [← hw, ← hw, hr, hr, h w]
  · apply hg
    rw [← hr, ← hr, hw, hw]
    exact h w

/-- 3. So such an operation merges none. -/
theorem so_it_merges_none (step : A → S → S) (read : S → O) (f : S → S) (h : RespectsFutures step read f)
    (back : ∀ x y, SameFuture step read (f x) (f y) → SameFuture step read x y) : MergesNone step read f h := by
  intro p q e
  induction p using Quotient.inductionOn with
  | h x =>
    induction q using Quotient.inductionOn with
    | h y =>
      apply Quotient.sound
      exact back x y (Quotient.exact e)

/-- 4. Reversible on profiles merges none. -/
theorem reversible_on_profiles_merges_none (step : A → S → S) (read : S → O) (f : S → S)
    (h : RespectsFutures step read f) (r : ReversibleOnProfiles step read f h) : MergesNone step read f h := by
  obtain ⟨g, hl, -⟩ := r
  exact hl.injective

/-- 5. On finitely many causal states, merging none is reversal on profiles. -/
theorem on_finitely_many_futures_merging_none_is_reversal_on_profiles (step : A → S → S) (read : S → O)
    [Finite (CausalState step read)] (f : S → S) (h : RespectsFutures step read f) :
    MergesNone step read f h ↔ ReversibleOnProfiles step read f h := by
  constructor
  · intro hi
    have hb : Function.Bijective (onCausal step read f h) := Finite.injective_iff_bijective.1 hi
    obtain ⟨g, hl, hr⟩ := Function.bijective_iff_has_inverse.1 hb
    exact ⟨g, hl, hr⟩
  · exact reversible_on_profiles_merges_none step read f h

end APFSib.Profiles
