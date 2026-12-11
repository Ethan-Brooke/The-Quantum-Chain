/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFPaper5_K1_the_wave_without_end_needs_only_that_no_run_of_perturbations_tells_the_returned_state_from_the_held_one
title: The wave without end of pass 189, under a weaker reading: it is enough that what the keeper leaves is held and that no run of perturbations tells it from the state as it was; the form of pass 189 gives that
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 06:39 Pacific time ("Yes"), given to this seat's question "Shall I
 bring the crossing and the wave into this world next?" A direction. No ruling.
 CONSULTED FIRST. Thm_APFPaper5_K1_put_back_up_to_a_change_the_perturbations_cannot_see_gives_the_wave_...
 (this seat's, pass 189), whose proof is followed with the change of state replaced by what it was used
 for. Thm_APFPaper1_Enforce_a_distinction_that_no_free_protocol_maintains_is_turned_over_... (pass 184)
 for: some perturbation turns the side over. Thm_APFPaper5_K1_the_two_ends_of_a_mark_make_the_wave_...
 (pass 187) for the wave at even and at odd steps. FOUNDATION_INPUTS is not consumed.
status: PROVED ON NAMED HYPOTHESES, as pass 189's theorem was. The hypotheses are those of pass 184 (to
 maintain the side against the perturbations is to keep; some protocol does not keep and changes no
 side) and, in place of pass 189's, that the protocol puts a held state back as far as runs of
 perturbations can tell. Nothing follows from the declared forms.
statement: being told apart by no run is reflexive and transitive; a protocol that puts a held state back
 up to a change the perturbations cannot see puts it back as far as runs can tell; under the hypotheses
 of pass 184 and that weaker reading the wave runs without end.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFPaper5_K1_PutBackAsFarAsRunsOfPerturbationsCanTell
import Theorems.Thm_APFPaper5_K1_put_back_up_to_a_change_the_perturbations_cannot_see_gives_the_wave_without_end_and_with_the_ring_in_the_state_the_change_is_both_outputs_turned_over

set_option autoImplicit false
namespace APFPaper5.K1
open LawsOfForm APFPaper1.Enforce

theorem no_run_tells_a_state_from_itself {X : Type*} (pert : Set (X → X)) (d : X → Bool) (x : X) :
    ToldApartByNoRun pert d x x := fun _ _ => rfl

theorem told_apart_by_no_run_passes_along {X : Type*} (pert : Set (X → X)) (d : X → Bool)
    (z y x : X) (h1 : ToldApartByNoRun pert d z y) (h2 : ToldApartByNoRun pert d y x) :
    ToldApartByNoRun pert d z x := fun ts hts => (h1 ts hts).trans (h2 ts hts)

/-- The form of pass 189 gives this one. -/
theorem put_back_up_to_a_change_they_cannot_see_is_put_back_as_far_as_runs_can_tell {X P : Type*}
    (pert : Set (X → X)) (held : X → Prop) (d : X → Bool) (after : P → (X → X) → X → X) (p : P)
    (hC : PutsBackUpToUnseen pert held d after p) :
    PutsBackAsFarAsRunsCanTell pert held d after p := by
  intro t ht x hx
  obtain ⟨g, hg, eg⟩ := hC t ht x hx
  rw [eg]
  exact ⟨hg.2.1 x hx, fun ts hts =>
    (no_run_of_perturbations_tells_a_change_they_cannot_see_from_no_change pert held d g hg ts hts
      x).2⟩

/-- Under the hypotheses of pass 184, a protocol that puts a held state back as far as runs of
perturbations can tell is struck again and again: the wave runs without end. -/
theorem put_back_as_far_as_runs_can_tell_gives_the_wave_without_end
    {X P : Type*} (pert : Set (X → X)) (held : X → Prop) (d : X → Bool)
    (after : P → (X → X) → X → X) (keeps : P → Prop)
    (hdraw : ∀ p, MaintainsAgainst pert held d (after p) → keeps p)
    (n : P) (hn : ¬ keeps n) (hfree : ∀ t x, d (after n t x) = d (t x))
    (p : P) (hR : PutsBackAsFarAsRunsCanTell pert held d after p) :
    ∃ t ∈ pert, ∃ x, held x ∧ ∃ e : Nat → X, e 0 = x ∧
      ∀ j, held (e j) ∧ e (j + 1) = after p t (e j) ∧ ToldApartByNoRun pert d (e j) x ∧
        d (e j) = oscillator (d x) (2 * j) ∧ d (t (e j)) = oscillator (d x) (2 * j + 1) := by
  obtain ⟨t, ht, x, hx, hne⟩ :=
    some_perturbation_turns_the_side_over pert held d after keeps hdraw n hn hfree
  have e1 : d (t x) = !(d x) := by
    cases h1 : d (t x) <;> cases h2 : d x <;> simp_all
  have inv : ∀ j, held ((fun y => after p t y)^[j] x) ∧
      ToldApartByNoRun pert d ((fun y => after p t y)^[j] x) x := by
    intro j
    induction j with
    | zero => exact ⟨hx, no_run_tells_a_state_from_itself pert d x⟩
    | succ j ih =>
      obtain ⟨hj, hsame⟩ := ih
      obtain ⟨hheld, hback⟩ := hR t ht _ hj
      have es : (fun y => after p t y)^[j + 1] x = after p t ((fun y => after p t y)^[j] x) :=
        Function.iterate_succ_apply' _ _ _
      rw [es]
      exact ⟨hheld, told_apart_by_no_run_passes_along pert d _ _ x hback hsame⟩
  refine ⟨t, ht, x, hx, fun j => (fun y => after p t y)^[j] x, rfl, fun j => ?_⟩
  obtain ⟨hj, hsame⟩ := inv j
  refine ⟨hj, Function.iterate_succ_apply' _ _ _, hsame, ?_, ?_⟩
  · have h0 : d ((fun y => after p t y)^[j] x) = d x :=
      hsame [] (fun s hs => absurd hs (List.not_mem_nil))
    show d ((fun y => after p t y)^[j] x) = oscillator (d x) (2 * j)
    rw [h0]
    exact (the_wave_at_even_and_at_odd_steps (d x) j).1.symm
  · have h1 : d (t ((fun y => after p t y)^[j] x)) = d (t x) :=
      hsame [t] (fun s hs => by rw [List.mem_singleton.mp hs]; exact ht)
    show d (t ((fun y => after p t y)^[j] x)) = oscillator (d x) (2 * j + 1)
    rw [h1, e1]
    exact (the_wave_at_even_and_at_odd_steps (d x) j).2.symm

end APFPaper5.K1
