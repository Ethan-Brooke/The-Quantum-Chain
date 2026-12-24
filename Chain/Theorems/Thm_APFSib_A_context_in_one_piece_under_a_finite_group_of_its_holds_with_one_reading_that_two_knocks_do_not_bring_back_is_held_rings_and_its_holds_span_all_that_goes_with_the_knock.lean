/-
name: APFSib_A_context_in_one_piece_under_a_finite_group_of_its_holds_with_one_reading_that_two_knocks_do_not_bring_back_is_held_rings_and_its_holds_span_all_that_goes_with_the_knock
title: A context in one piece under a finite group of its holds, with one reading that two knocks do not bring back, is held rings and its holds span all that goes with the knock
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the case tied together (Closet sib/Research/The_case_tied_together_2026-12-23), 23 December 2026, 18:35. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 stepMat_reads, one_piece_of_its_own_holds, once_is_enough, knock_tables, one_sentence_for_two_calls, without_the_second_it_fails.
note: That a context is one piece is a meaning and not an input. The second premise is not had from the calculus for every context (Auditor 309). Call 8 and records 165 and 193 stay in the count (Auditor 309). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_AStepOnAListOfOutputsAsATableAndAFiniteGroupOfHoldsThatGoWithOneCommonKnock
import Theorems.Thm_APFSib_A_list_of_outputs_with_a_common_knock_is_held_rings_exactly_when_it_is_one_piece_and_there_is_one_way_round_its_outputs_that_no_hold_changes
import Theorems.Thm_APFSib_A_finite_family_of_steps_with_their_ways_back_that_makes_a_context_one_piece_makes_its_way_round_a_quarter_turn_and_has_every_complex_matrix_among_its_weighted_sums
import Definitions.Def_APFSib_AWayRoundTheOutputsOfAListThatNoHoldChangesAndAListThatIsOnePiece
import Definitions.Def_APFSib_AFamilyOfStepsThatLeavesAContextOnePiece

set_option autoImplicit false

namespace APFSib.OneSentence

open Matrix APFSib.MobiusOccupant.ContextHoldReach APFSib.RingsFromTheKnock APFSib.EnoughHolds

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- It is that step: read on the signs of a reading, it gives the signs of the reading after the step. -/
theorem stepMat_reads (ρ : Equiv.Perm S) (t : S → Bool) (o : S → Bool) :
    stepMat ρ t *ᵥ (fun q => sg (o q)) = fun p => sg (turn ρ t o p) := by
  funext p
  simp [stepMat, mulVec, dotProduct, turn, sg_xor, mul_comm]

theorem stepMat_mul (ρ ρ' : Equiv.Perm S) (t t' : S → Bool) :
    stepMat ρ t * stepMat ρ' t' = stepMat (ρ.trans ρ') fun p => xor (t p) (t' (ρ p)) := by
  ext p q
  rw [Matrix.mul_apply, Finset.sum_eq_single (ρ p)]
  · simp [stepMat, sg_xor]
  · intro r _ hr; simp [stepMat, Ne.symm hr]
  · intro h; exact absurd (Finset.mem_univ _) h

omit [Fintype S] in
theorem stepMat_inj {ρ ρ' : Equiv.Perm S} {t t' : S → Bool} (h : stepMat ρ t = stepMat ρ' t') (p : S) : ρ p = ρ' p ∧ t p = t' p := by
  have h1 := congrFun (congrFun h p) (ρ p)
  simp only [stepMat, if_true] at h1
  by_cases hp : ρ' p = ρ p
  · rw [if_pos hp] at h1; exact ⟨hp.symm, sg_inj h1⟩
  · rw [if_neg hp] at h1; exact absurd h1 (sg_ne _)

/-- Two steps give the same in either order, as steps, when they do as tables. -/
theorem goes_with_of_tables (π ρ : Equiv.Perm S) (s t : S → Bool) (h : stepMat ρ t * stepMat π s = stepMat π s * stepMat ρ t) :
    GoesWith π s ρ t := by
  rw [stepMat_mul, stepMat_mul] at h
  rw [goes_in_places]
  intro p
  obtain ⟨h1, h2⟩ := stepMat_inj h p
  refine ⟨h1, ?_⟩
  rw [Bool.xor_comm (s (ρ p)), Bool.xor_comm (t (π p))]; exact h2

theorem stepMat_transpose_mul (ρ : Equiv.Perm S) (t : S → Bool) : (stepMat ρ t)ᵀ * stepMat ρ t = 1 := by
  ext p q
  rw [Matrix.mul_apply, Finset.sum_eq_single (ρ.symm p)]
  · by_cases h : p = q
    · subst h; simp [stepMat, sg_mul_self]
    · simp [stepMat, h]
  · intro r _ hr
    have : ρ r ≠ p := fun h => hr (by rw [← h, Equiv.symm_apply_apply])
    simp [stepMat, this]
  · intro h; exact absurd (Finset.mem_univ _) h

variable {ι : Type*} [Group ι] {π : Equiv.Perm S} {s : S → Bool}

/-- The way back of a step is the step read the other way. -/
theorem way_back (H : Holds ι π s) (g : ι) : H.φ g⁻¹ = (H.φ g)ᵀ := by
  obtain ⟨ρ, t, h⟩ := H.steps g
  have h1 : (H.φ g)ᵀ * H.φ g = 1 := by rw [h]; exact stepMat_transpose_mul ρ t
  have h2 : H.φ g * H.φ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  calc H.φ g⁻¹ = (H.φ g)ᵀ * H.φ g * H.φ g⁻¹ := by rw [h1, Matrix.one_mul]
    _ = (H.φ g)ᵀ := by rw [Matrix.mul_assoc, h2, Matrix.mul_one]

/-- One piece under its own holds is one piece under every step that goes with the knock. -/
theorem one_piece_of_its_own_holds (H : Holds ι π s) (h1 : OnePieceFor H.φ) : OnePiece π s := by
  intro A sym inv
  obtain ⟨c, hc⟩ := h1 (Matrix.of A) (by ext p q; exact sym q p) fun g => by
    obtain ⟨ρ, t, h⟩ := H.steps g
    have gw : GoesWith π s ρ t := goes_with_of_tables π ρ s t (by rw [← h]; exact H.common g)
    rw [h]
    ext p q
    have e := inv ρ t gw p (ρ.symm q)
    rw [Equiv.apply_symm_apply] at e
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (ρ p), Finset.sum_eq_single (ρ.symm q)]
    · simp only [stepMat, if_true, Equiv.apply_symm_apply, Matrix.of_apply]
      rw [e]
      calc sg (t p) * (sg (t p) * sg (t (ρ.symm q)) * A p (ρ.symm q))
          = sg (t p) * sg (t p) * (sg (t (ρ.symm q)) * A p (ρ.symm q)) := by ring
        _ = _ := by rw [sg_mul_self]; ring
    · intro r _ hr
      have : ρ r ≠ q := fun h' => hr (by rw [← h', Equiv.symm_apply_apply])
      simp [stepMat, this]
    · intro h'; exact absurd (Finset.mem_univ _) h'
    · intro r _ hr; simp [stepMat, Ne.symm hr]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  refine ⟨c, fun p => ?_, fun p q hpq => ?_⟩
  · have := congrFun (congrFun hc p) p; simpa using this
  · have := congrFun (congrFun hc p) q; simpa [hpq] using this

omit [Fintype S] [DecidableEq S] in
/-- **1. If two knocks fail to bring back even one reading at one output, a context in one piece turns over throughout.** -/
theorem once_is_enough (h1 : OnePiece π s) (h2 : ∃ o p, turn π s (turn π s o) p ≠ o p) : TwiceIsOver π s := by
  obtain ⟨o, p, h2⟩ := h2
  rcases only_three_knocks π s h1 with h | h | h
  · exact absurd (by rw [h, h]) h2
  · exact absurd (by rw [h, h, Bool.not_not]) h2
  · exact h

theorem knock_tables (h : TwiceIsOver π s) : (stepMat π s)ᵀ = -stepMat π s ∧ stepMat π s * stepMat π s = -1 := by
  have hp := twice_in_places π s h
  constructor
  · ext p q
    rw [transpose_apply, Matrix.neg_apply]
    by_cases hq : π p = q
    · subst hq; simp [stepMat, (hp p).1, (hp p).2, sg_not]
    · have : π q ≠ p := fun h' => hq (by rw [← h', (hp q).1])
      simp [stepMat, hq, this]
  · rw [stepMat_mul]
    ext p q
    rw [Matrix.neg_apply, Matrix.one_apply]
    simp only [stepMat, Equiv.trans_apply, (hp p).1, (hp p).2]
    by_cases h' : p = q
    · simp only [h', if_true]; cases s q <;> simp [sg]
    · simp [h']

/-- **2. One sentence for two calls.** Let a context list some outputs and have some holds, the common knock among them. Say of it one
thing: it is one piece, with no table alike both ways that none of its own holds ever changes, but a number. And let two knocks fail
once to bring a reading back. Then
(i) it is held rings, throughout, and the knock is their common knock;
(ii) every table that goes with the knock is a weighted sum of its own holds, with the weights given. On `n` rings those are the
complex matrices of `n` rows. So no hold has to be supposed that is not there. -/
theorem one_sentence_for_two_calls [Fintype ι] (H : Holds ι π s) (h1 : OnePieceFor H.φ) (h2 : ∃ o p, turn π s (turn π s o) p ≠ o p) :
    (∃ (n : ℕ) (e : S ≃ Fin n × Bool), ∀ o : Outs n, turn π s (o ∘ e) = cknock o ∘ e) ∧
      ∀ Z : Matrix S S ℝ, Z * stepMat π s = stepMat π s * Z →
        (Fintype.card S : ℝ) • ∑ g, trace ((H.φ g)ᵀ * Z) • H.φ g = (2 * Fintype.card ι : ℝ) • Z := by
  have ht := once_is_enough (one_piece_of_its_own_holds H h1) h2
  obtain ⟨k1, k2⟩ := knock_tables ht
  exact ⟨a_knock_whose_double_turns_all_over_makes_rings π s ht,
    fun Z hZ => one_piece_is_enough H.φ (way_back H) _ H.knock k1 k2 H.common h1 Z hZ⟩

/-- **3. Both halves are needed.** One output that the knock turns over is one piece, and is no ring: two knocks always bring it back. -/
theorem without_the_second_it_fails : OnePiece (Equiv.refl (Fin 1)) (fun _ => true) ∧
    ∀ o p, turn (Equiv.refl (Fin 1)) (fun _ => true) (turn (Equiv.refl (Fin 1)) (fun _ => true) o) p = o p := by
  refine ⟨fun A _ _ => ⟨A 0 0, fun p => by fin_cases p; rfl, fun p q h => absurd (Subsingleton.elim p q) h⟩, fun o p => ?_⟩
  simp [turn]

end APFSib.OneSentence
