/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-14; not gated, not reviewed)
name: APFB02_cube_in_use
title: With "every combination of sides of every finite family is held": the states of a region map onto its alignments; a region of n distinctions has at least two to the n states, and exactly that many when its distinctions tell its states apart; the relation takes every value; on two distinctions a hold with the three stated properties is the quarter turn on the states themselves
inputs_revision: 2026-11-14.1
revision_note: the hypothesis hcube of these theorems is the finite-set form of the sentence added to B02 at
 FOUNDATION_INPUTS revision 2026-11-14.1, so it is now supplied by B02. The hypothesis hsep (a region's distinctions tell
 its states apart) and the two hold hypotheses are named clauses and are NOT in the inputs.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's statement of 2026-11-14 03:04 HST ("every combination of sides of every finite family is
 held - this is good can we use it"). Def_APFB02_EachTakesBothSides (EveryCombinationHeld).
 Thm_APFPaper5_K1_quarter_turn_forced_on_two. Thm_APFPaper5_K1_every_side_pattern.
 The author's ruling of 2026-11-13 17:53 HST ("record is an alignment of distinctions").
consumes_inputs: none as hypotheses. The clause is carried as the hypothesis hcube in every theorem.
statement: write pat x for the alignment a state x holds: the side of each distinction at x.
 (allSidesHeld_of_everyCombinationHeld, states_onto_alignments) under hcube, for a finite set of distinctions,
 every alignment is the alignment of some state.
 (card_states_ge) so a region with n distinctions has at least 2^n states.
 (states_are_the_alignments, card_states_eq) if in addition states that agree on every distinction are the
 same state (hsep), the states correspond one to one with the alignments, and there are exactly 2^n.
 (relation_takes_every_value) under hcube, for every finite family S and every part T of it, two states are
 opposed on S exactly as many times as T has members.
 (two_distinctions_four_states) with two distinctions, hcube and hsep: four states.
 (quarter_turn_on_the_states_of_two_distinctions) with two distinctions, hcube and hsep, let H be a map of
 states that keeps the overlap of the alignments of every two states, takes a state x0 to one opposed to it on
 exactly one distinction, and does not bring x0 back in two steps. Then two steps of H take x0 to the state
 with the opposite alignment, and for every state x the overlap of H x with x0 is minus the overlap of x with
 H x0, and the overlap of H x with H x0 is the overlap of x with x0.
reading: the count route of passes 31 to 35 was proved for alignments. With the clause, and with hsep, it is
 about the states of a region. "A record is an alignment of distinctions" is then a theorem about states.
not_claimed: the clause itself (a named clause, not one of the eight declared inputs); hsep (supplied: that
 the region's distinctions tell its states apart); that any such H is admitted; anything continuous.
-/
import Definitions.Def_APFB02_EachTakesBothSides
import Theorems.Thm_APFPaper5_K1_quarter_turn_forced_on_two
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card

set_option autoImplicit false

namespace APFPaper5.K1

theorem allSidesHeld_of_everyCombinationHeld {X D : Type*} [Fintype D] (reads : D → X → Bool)
    (hcube : APFB02.EveryCombinationHeld reads) : AllSidesHeld reads := by
  intro v
  obtain ⟨x, hx⟩ := hcube Finset.univ v
  exact ⟨x, fun d => hx d (Finset.mem_univ d)⟩

theorem states_onto_alignments {X D : Type*} [Fintype D] (reads : D → X → Bool)
    (hcube : APFB02.EveryCombinationHeld reads) :
    Function.Surjective (fun (x : X) (d : D) => reads d x) := by
  intro v
  obtain ⟨x, hx⟩ := allSidesHeld_of_everyCombinationHeld reads hcube v
  exact ⟨x, funext hx⟩

theorem card_states_ge {X D : Type*} [Fintype X] [Fintype D] [DecidableEq D]
    (reads : D → X → Bool) (hcube : APFB02.EveryCombinationHeld reads) :
    2 ^ Fintype.card D ≤ Fintype.card X := by
  have h := Fintype.card_le_of_surjective _ (states_onto_alignments reads hcube)
  rw [Fintype.card_fun, Fintype.card_bool] at h
  exact h

theorem states_are_the_alignments {X D : Type*} [Fintype D] (reads : D → X → Bool)
    (hcube : APFB02.EveryCombinationHeld reads)
    (hsep : ∀ x y : X, (∀ d : D, reads d x = reads d y) → x = y) :
    ∃ e : X ≃ (D → Bool), ∀ x : X, e x = fun d => reads d x :=
  ⟨Equiv.ofBijective (fun (x : X) (d : D) => reads d x)
      ⟨fun x y h => hsep x y (fun d => congrFun h d), states_onto_alignments reads hcube⟩,
    fun _ => rfl⟩

theorem card_states_eq {X D : Type*} [Fintype X] [Fintype D] [DecidableEq D]
    (reads : D → X → Bool) (hcube : APFB02.EveryCombinationHeld reads)
    (hsep : ∀ x y : X, (∀ d : D, reads d x = reads d y) → x = y) :
    Fintype.card X = 2 ^ Fintype.card D := by
  obtain ⟨e, _⟩ := states_are_the_alignments reads hcube hsep
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool]

theorem relation_takes_every_value {X D : Type*} [DecidableEq D] (reads : D → X → Bool)
    (hcube : APFB02.EveryCombinationHeld reads) (S T : Finset D) (hT : T ⊆ S) :
    ∃ x y : X,
      opposeOn S (fun d => reads d x) (fun d => reads d y) = (T.card : ℝ) ∧
      overlapOn S (fun d => reads d x) (fun d => reads d y)
        = (S.card : ℝ) - 2 * (T.card : ℝ) := by
  obtain ⟨x, hx⟩ := hcube S (fun _ => true)
  obtain ⟨w, hw1, hw2⟩ := every_number_of_oppositions_occurs S T hT (fun _ : D => true)
  obtain ⟨y, hy⟩ := hcube S w
  have e1 : opposeOn S (fun d => reads d x) (fun d => reads d y)
      = opposeOn S (fun _ : D => true) w := by
    unfold opposeOn
    exact Finset.sum_congr rfl (fun d hd => by
      show (if reads d x = reads d y then (0 : ℝ) else 1) = if true = w d then 0 else 1
      rw [hx d hd, hy d hd])
  have e2 : overlapOn S (fun d => reads d x) (fun d => reads d y)
      = overlapOn S (fun _ : D => true) w := by
    unfold overlapOn
    exact Finset.sum_congr rfl (fun d hd => by
      show side (reads d x) * side (reads d y) = side true * side (w d)
      rw [hx d hd, hy d hd])
  exact ⟨x, y, by rw [e1]; exact hw1, by rw [e2]; exact hw2⟩

theorem two_distinctions_four_states {X : Type*} [Fintype X] (reads : Fin 2 → X → Bool)
    (hcube : APFB02.EveryCombinationHeld reads)
    (hsep : ∀ x y : X, (∀ d : Fin 2, reads d x = reads d y) → x = y) :
    Fintype.card X = 4 := by
  rw [card_states_eq reads hcube hsep, Fintype.card_fin]
  norm_num

theorem quarter_turn_on_the_states_of_two_distinctions {X : Type*} (reads : Fin 2 → X → Bool)
    (hcube : APFB02.EveryCombinationHeld reads)
    (hsep : ∀ x y : X, (∀ d : Fin 2, reads d x = reads d y) → x = y)
    (H : X → X)
    (hiso : ∀ x y : X,
      overlapOn Finset.univ (fun d => reads d (H x)) (fun d => reads d (H y))
        = overlapOn Finset.univ (fun d => reads d x) (fun d => reads d y))
    (x0 : X)
    (hstep : overlapOn Finset.univ (fun d => reads d x0) (fun d => reads d (H x0)) = 0)
    (hmoves : H (H x0) ≠ x0) :
    (fun d => reads d (H (H x0))) = opposite (fun d => reads d x0) ∧
    ∀ x : X,
      overlapOn Finset.univ (fun d => reads d (H x)) (fun d => reads d x0)
        = - overlapOn Finset.univ (fun d => reads d x) (fun d => reads d (H x0)) ∧
      overlapOn Finset.univ (fun d => reads d (H x)) (fun d => reads d (H x0))
        = overlapOn Finset.univ (fun d => reads d x) (fun d => reads d x0) := by
  obtain ⟨e, he⟩ := states_are_the_alignments reads hcube hsep
  have hsymm : ∀ v : Fin 2 → Bool, (fun d => reads d (e.symm v)) = v := by
    intro v
    rw [← he (e.symm v), Equiv.apply_symm_apply]
  have hback : ∀ x : X, e.symm (fun d => reads d x) = x := by
    intro x
    rw [← he x, Equiv.symm_apply_apply]
  obtain ⟨g, hgdef⟩ : ∃ g : (Fin 2 → Bool) → Fin 2 → Bool,
      ∀ v : Fin 2 → Bool, g v = fun d => reads d (H (e.symm v)) := ⟨_, fun _ => rfl⟩
  have hg : ∀ x : X, g (fun d => reads d x) = fun d => reads d (H x) := by
    intro x
    rw [hgdef, hback x]
  have hisog : ∀ v w : Fin 2 → Bool,
      overlapOn Finset.univ (g v) (g w) = overlapOn Finset.univ v w := by
    intro v w
    rw [hgdef v, hgdef w, hiso, hsymm v, hsymm w]
  have hstepg : overlapOn Finset.univ (fun d => reads d x0) (g (fun d => reads d x0)) = 0 := by
    rw [hg x0]
    exact hstep
  have hmovesg : g (g (fun d => reads d x0)) ≠ fun d => reads d x0 := by
    rw [hg x0, hg (H x0)]
    intro h
    exact hmoves (hsep _ _ (fun d => congrFun h d))
  have hq := quarter_turn_forced_on_two g hisog (fun d => reads d x0) hstepg hmovesg
  rw [hg x0, hg (H x0)] at hq
  refine ⟨hq, fun x => ?_⟩
  have ht := two_distinctions_turn_from_three_facts g hisog (fun d => reads d x0) hstepg hmovesg
    (fun d => reads d x)
  rw [hg x, hg x0] at ht
  exact ht

end APFPaper5.K1
