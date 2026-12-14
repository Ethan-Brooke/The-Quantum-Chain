/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-12, pass 645; not gated, not reviewed)
name: APFOccupant_E4s_outputs_are_a_two_stage_Mobius_counter_one_output_per_knock_and_the_heading_turn_is_no_one_ring_step_three_shears_give_it_only_through_states_not_holds
title: E4's outputs are a two-stage Möbius counter, one output per knock; the heading turn, a hold, is no one-ring
 step, and three one-ring shears give it only through states that are not holds
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-12 22:50 Pacific: "Type steps too", on MSG builder 364's plan, steps
 (a) to (d). Built on K1's ring (side and eight marks; held; knock), the master's "a settled state is one of four"
 and "a held ring knocked is held, its outputs a quarter turned", the chain's knock of one ring (D) and Sib's heading
 turn (headTurn). The twisted-ring (Johnson, Möbius) counter: a shift register whose last stage is fed back
 complemented.
status: PROVED (standard axioms).
statement: Part 1, E4. (1) On a held ring the side ties the two outputs: the side is drawn just when the outputs
 agree. (2) With the side undrawn, a knock copies mark 3 into mark 7 and leaves mark 3. (3) With the side drawn, a
 knock copies mark 7, crossed, into mark 3 and leaves mark 7. (4) So a knock sends the outputs (m3, m7) to
 (not m7, m3): the two-stage Möbius counter's step. (5) Exactly one output changes at each knock: mark 3 changes just when mark 7 does not. Part 2, two rings.
 (6) With ring j at 1 and ring k at i (odd relative count), the heading turn changes both rings. (7) So no step
 that leaves every ring but one as it was is the heading turn. (8) Three one-ring shears, ring j less ring k, ring k
 plus ring j, ring j less ring k, compose to the heading turn on (z_j, z_k). (9) The first shear does not keep
 sizes (from (1, 1) to (0, 1)), while the heading turn keeps them: the shears are not holds.
note: What it shows. E4 performs the round one latch at a time because its side ties its two outputs (1 to 5).
 Between two rings nothing ties them: where their relative count is odd the round moves both (6, 7). Done by
 one-ring steps it needs at least two, and the three shears pass through states whose sizes differ, so they are not
 holds (8, 9). The one-ring holds (the knocks) never give it (Sib 427, statements 23 and 24). So the heading turn as
 a hold is a step on two rings at once: record 144's carry. What stays a premise is that two rings of a context
 may be joined in one such hold. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_the_family_on_Spencer_Browns_ring_a_held_ring_knocked_turns_its_outputs_a_quarter_and_the_chains_ends_at_a_place_and_at_the_field_hold_on_the_ring
import Theorems.Thm_APFPaper5_K1_a_settled_state_of_Spencer_Browns_modulator_is_fixed_by_its_two_outputs_and_on_Sibs_tallies_what_the_number_does_not_see_is_ways_tallied_with_their_reverses
import Definitions.Def_APFSib_TheHeadingTurnOfTwoRingsOfAContextAndTheRealAlgebraTheRingKnocksAndHeadingTurnsGenerate

set_option autoImplicit false

namespace APFOccupant.MobiusCounter

open APFPaper5.K1.SideAndRing (St held knock)
open APFSib.HeadingTurn Matrix Complex

/-! ## Part 1. E4's outputs are a two-stage Möbius counter -/

/-- **1.** On a held ring the side ties the two outputs: the side is drawn just when the outputs agree. -/
theorem on_a_held_ring_the_side_is_drawn_just_when_the_outputs_agree (z : St) (hz : held z) :
    (z.1 = true ↔ z.2 3 = z.2 7) := by
  obtain ⟨a, s⟩ := z
  rcases APFPaper5.K1.SettledByTwoOutputs.a_settled_state_is_one_of_four a s hz with
    ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide

/-- **2.** With the side undrawn, a knock copies mark 3 into mark 7 and leaves mark 3. -/
theorem side_undrawn_the_knock_copies_mark_3_into_mark_7 (z : St) (hz : held z) (h : z.1 = false) :
    (knock z).2 3 = z.2 3 ∧ (knock z).2 7 = z.2 3 := by
  obtain ⟨-, h3, h7⟩ := APFOne.TheFamilyOnTheRing.a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter z hz
  have ht := on_a_held_ring_the_side_is_drawn_just_when_the_outputs_agree z hz
  rw [h] at ht
  refine ⟨?_, h7⟩
  rw [h3]
  cases h3' : z.2 3 <;> cases h7' : z.2 7 <;> simp_all

/-- **3.** With the side drawn, a knock copies mark 7, crossed, into mark 3 and leaves mark 7. -/
theorem side_drawn_the_knock_copies_mark_7_crossed_into_mark_3 (z : St) (hz : held z) (h : z.1 = true) :
    (knock z).2 7 = z.2 7 ∧ (knock z).2 3 = !(z.2 7) := by
  obtain ⟨-, h3, h7⟩ := APFOne.TheFamilyOnTheRing.a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter z hz
  have ht := (on_a_held_ring_the_side_is_drawn_just_when_the_outputs_agree z hz).1 h
  exact ⟨h7.trans ht, h3⟩

/-- **4.** So a knock sends the outputs (m3, m7) to (not m7, m3): the two-stage Möbius counter's step. -/
theorem the_knock_is_the_two_stage_Mobius_counters_step (z : St) (hz : held z) :
    ((knock z).2 3, (knock z).2 7) = (!(z.2 7), z.2 3) := by
  obtain ⟨-, h3, h7⟩ := APFOne.TheFamilyOnTheRing.a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter z hz
  rw [h3, h7]

/-- **5.** Exactly one output changes at each knock. -/
theorem exactly_one_output_changes_at_each_knock (z : St) (hz : held z) :
    ((knock z).2 3 ≠ z.2 3 ↔ ¬ (knock z).2 7 ≠ z.2 7) := by
  obtain ⟨-, h3, h7⟩ := APFOne.TheFamilyOnTheRing.a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter z hz
  rw [h3, h7]
  cases z.2 3 <;> cases z.2 7 <;> decide

/-! ## Part 2. Two rings -/

variable {n : ℕ}

/-- The heading turn read on two rings and the rest. -/
private theorem heading_turn_action (j k : Fin n) (hjk : j ≠ k) (v : Fin n → ℂ) :
    (headTurn j k *ᵥ v) j = -v k ∧ (headTurn j k *ᵥ v) k = v j := by
  constructor
  · simp only [mulVec, dotProduct, headTurn, of_apply]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [hb, hjk]
    · simp
  · simp only [mulVec, dotProduct, headTurn, of_apply]
    rw [Finset.sum_eq_single j]
    · simp [Ne.symm hjk]
    · intro b _ hb; simp [hb, Ne.symm hjk]
    · simp

/-- **6.** With ring j at 1 and ring k at i (odd relative count), the heading turn changes both rings. -/
theorem at_odd_relative_count_the_heading_turn_changes_both_rings (j k : Fin n) (hjk : j ≠ k)
    (v : Fin n → ℂ) (hj : v j = 1) (hk : v k = I) :
    (headTurn j k *ᵥ v) j ≠ v j ∧ (headTurn j k *ᵥ v) k ≠ v k := by
  obtain ⟨h1, h2⟩ := heading_turn_action j k hjk v
  rw [h1, h2, hj, hk]
  constructor
  · intro h
    have := congrArg Complex.im h
    simp at this
  · intro h
    have := congrArg Complex.im h
    simp at this

/-- **7.** No step that leaves every ring but one as it was is the heading turn. -/
theorem no_one_ring_step_is_the_heading_turn (j k : Fin n) (hjk : j ≠ k)
    (M : Matrix (Fin n) (Fin n) ℂ) (r : Fin n)
    (hM : ∀ (v : Fin n → ℂ) (a : Fin n), a ≠ r → (M *ᵥ v) a = v a) : M ≠ headTurn j k := by
  intro hEq
  let v : Fin n → ℂ := fun a => if a = j then 1 else if a = k then I else 0
  have hj : v j = 1 := by simp [v]
  have hk : v k = I := by simp [v, Ne.symm hjk]
  obtain ⟨c1, c2⟩ := at_odd_relative_count_the_heading_turn_changes_both_rings j k hjk v hj hk
  rw [← hEq] at c1 c2
  by_cases hr : j = r
  · exact c2 (hM v k (fun h => hjk (hr.trans h.symm)))
  · exact c1 (hM v j hr)

/-- **8.** Three one-ring shears (ring j less ring k; ring k plus ring j; ring j less ring k) compose to the
heading turn on the two rings' numbers. -/
theorem three_one_ring_shears_give_the_heading_turn (a b : ℂ) :
    let s1 : ℂ × ℂ → ℂ × ℂ := fun x => (x.1 - x.2, x.2)
    let s2 : ℂ × ℂ → ℂ × ℂ := fun x => (x.1, x.2 + x.1)
    s1 (s2 (s1 (a, b))) = (-b, a) := by
  simp only [Prod.mk.injEq]
  constructor <;> ring

/-- **9.** The first shear does not keep sizes, while the heading turn does: the shears are not holds. -/
theorem the_shears_are_not_holds_and_the_heading_turn_keeps_sizes :
    normSq ((1 : ℂ) - 1) + normSq (1 : ℂ) ≠ normSq (1 : ℂ) + normSq (1 : ℂ) ∧
      ∀ a b : ℂ, normSq (-b) + normSq a = normSq a + normSq b := by
  refine ⟨by norm_num, fun a b => ?_⟩
  rw [Complex.normSq_neg]
  ring

end APFOccupant.MobiusCounter
