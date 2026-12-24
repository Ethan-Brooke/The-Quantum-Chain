/-
name: APFSib_A_list_of_outputs_with_a_common_knock_is_held_rings_exactly_when_it_is_one_piece_and_there_is_one_way_round_its_outputs_that_no_hold_changes
title: A list of outputs with a common knock is held rings exactly when it is one piece and there is one way round its outputs that no hold changes
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, call 8 and record 193 tested (Closet sib/Research/Held_rings_tested_2026-12-23 and What_a_hold_is_2026-12-23), 23 December 2026, 17:55 and 18:12. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 bare_marks_have_no_way_round, on_rings_the_knock_is_a_way_round, on_rings_there_is_only_one_way_round, held_rings_exactly_when_one_piece_with_a_way_round.
note: A hold here is any rearrangement that goes with the common knock. That record 200 is said of a whole context is not shown (Auditor 308). Call 8 and record 193 stay in the count, and no saving is claimed. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_AWayRoundTheOutputsOfAListThatNoHoldChangesAndAListThatIsOnePiece
import Theorems.Thm_APFSib_A_list_of_outputs_with_a_common_knock_is_held_rings_exactly_when_no_reading_but_a_plain_number_stands_still_through_every_hold_and_its_knock_done_twice_is_not_nothing
import Definitions.Def_APFSib_AKnockThatDoesNothingOrTurnsEveryOutputOver

set_option autoImplicit false

namespace APFSib.RingsFromTheKnock

open APFSib.MobiusOccupant.ContextHoldReach

variable {S : Type*}

/-- **10. Bare marks have no way round.** -/
theorem bare_marks_have_no_way_round (π : Equiv.Perm S) (s : S → Bool) (h : Bare π s) (A : S → S → ℝ) : ¬ WayRound π s A := by
  classical
  rintro ⟨h1, ⟨p, q, h2⟩, h3⟩
  obtain ⟨c, -, h0⟩ := on_bare_marks_what_no_hold_changes_is_only_a_number π s h A h3
  by_cases hpq : p = q
  · subst hpq; exact h2 (by linarith [h1 p p])
  · exact h2 (h0 p q hpq)

theorem no_hold_changes_the_knock [DecidableEq S] (π : Equiv.Perm S) (s : S → Bool) : NoHoldChanges π s (knockTable π s) := by
  intro ρ t hg p q
  rw [goes_in_places] at hg
  unfold knockTable
  rw [(hg p).1]
  by_cases hq : π p = q
  · subst hq
    have := congrArg sg (hg p).2
    rw [sg_xor, sg_xor] at this
    simp only [if_true]
    calc sg (s (ρ p)) = sg (s (ρ p)) * sg (t p) * sg (t p) := by rw [mul_assoc, sg_mul_self, mul_one]
      _ = _ := by rw [this]; ring
  · rw [if_neg (fun h' => hq (ρ.injective h')), if_neg hq, mul_zero]

/-- **11. Rings have a way round, and it is their knock.** -/
theorem on_rings_the_knock_is_a_way_round [DecidableEq S] [Nonempty S] (π : Equiv.Perm S) (s : S → Bool)
    (h : TwiceIsOver π s) : WayRound π s (knockTable π s) := by
  have hp := twice_in_places π s h
  refine ⟨fun p q => ?_, ?_, no_hold_changes_the_knock π s⟩
  · unfold knockTable
    by_cases hq : π p = q
    · subst hq; rw [if_pos rfl, if_pos (hp p).1, (hp p).2, sg_not, neg_neg]
    · rw [if_neg hq, if_neg (fun h' => hq (by rw [← h', (hp q).1])), neg_zero]
  · obtain ⟨p⟩ := ‹Nonempty S›
    exact ⟨p, π p, by unfold knockTable; rw [if_pos rfl]; exact sg_ne _⟩

/-- **12. And they have only one,** up to how large and which hand: every way round the rings is a multiple of the knock. -/
theorem on_rings_there_is_only_one_way_round [DecidableEq S] (π : Equiv.Perm S) (s : S → Bool) (h : TwiceIsOver π s)
    (A : S → S → ℝ) (hA : WayRound π s A) : ∃ c : ℝ, c ≠ 0 ∧ ∀ p q, A p q = c * knockTable π s p q := by
  have hp := twice_in_places π s h
  -- the knock done on one end of `A` is alike both ways, and no hold changes it
  let B : S → S → ℝ := fun p q => sg (s p) * A (π p) q
  have key : ∀ p q, A (π p) (π q) = sg (s p) * sg (s q) * A p q := fun p q => hA.2.2 π s (fun o => rfl) p q
  have hB : NoHoldChanges π s B := fun ρ t hg p q => by
    have hg' := (goes_in_places π s ρ t).1 hg p
    have h1 := hA.2.2 ρ t hg (π p) q
    have h2 := congrArg sg hg'.2
    rw [sg_xor, sg_xor] at h2
    show sg (s (ρ p)) * A (π (ρ p)) (ρ q) = sg (t p) * sg (t q) * (sg (s p) * A (π p) q)
    rw [hg'.1, h1]
    calc sg (s (ρ p)) * (sg (t (π p)) * sg (t q) * A (π p) q)
        = (sg (s (ρ p)) * sg (t p)) * sg (t p) * sg (t (π p)) * sg (t q) * A (π p) q := by
          rw [mul_assoc (sg (s (ρ p))), sg_mul_self]; ring
      _ = sg (t (π p)) * sg (t (π p)) * sg (t p) * sg (t q) * (sg (s p) * A (π p) q) := by rw [h2]; ring
      _ = _ := by rw [sg_mul_self]; ring
  have hs : ∀ p q, B p q = B q p := fun p q => by
    have h1 := key p (π q)
    rw [(hp q).1, (hp q).2, sg_not] at h1
    show sg (s p) * A (π p) q = sg (s q) * A (π q) p
    rw [h1, hA.1 p (π q)]
    linear_combination (sg (s q) * A (π q) p) * sg_mul_self (s p)
  obtain ⟨c, hc, h0⟩ := on_rings_what_no_hold_changes_is_only_a_number π s h B hs hB
  have form : ∀ p q, A p q = -c * knockTable π s p q := fun p q => by
    -- `A p q` is read off `B (π p) q`
    have h1 : B (π p) q = sg (s (π p)) * A p q := by show sg (s (π p)) * A (π (π p)) q = _; rw [(hp p).1]
    rw [(hp p).2, sg_not] at h1
    unfold knockTable
    by_cases hq : π p = q
    · subst hq
      rw [hc] at h1; rw [if_pos rfl]
      linear_combination (sg (s p)) * h1 - A p (π p) * sg_mul_self (s p)
    · rw [h0 _ _ hq] at h1; rw [if_neg hq, mul_zero]
      have := sg_ne (s p)
      have h3 : sg (s p) * A p q = 0 := by linarith
      exact (mul_eq_zero.1 h3).resolve_left this
  refine ⟨-c, fun hc0 => ?_, form⟩
  obtain ⟨p, q, hpq⟩ := hA.2.1
  exact hpq (by rw [form, hc0, zero_mul])

/-- **13. "A context is held rings", from the two sentences.** A context is held rings exactly when it is one piece and there is a
way round its outputs. -/
theorem held_rings_exactly_when_one_piece_with_a_way_round [Fintype S] [Nonempty S] (π : Equiv.Perm S) (s : S → Bool) :
    (∃ (n : ℕ) (e : S ≃ Fin n × Bool), ∀ o : Outs n, turn π s (o ∘ e) = cknock o ∘ e) ↔
      OnePiece π s ∧ ∃ A, WayRound π s A := by
  classical
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := (held_rings_exactly_when_it_is_one_piece_and_its_knock_has_a_way_round π s).1 h
    refine ⟨h1, knockTable π s, on_rings_the_knock_is_a_way_round π s ?_⟩
    obtain ⟨n, e, h⟩ := h
    intro o p
    have ho : o = (o ∘ e.symm) ∘ e := by funext q; simp
    rw [ho, h, h]
    exact the_rings_knock_done_twice_turns_all_over _ _
  · rintro ⟨h, A, hA⟩
    rcases only_three_knocks π s h with h' | h' | h'
    · exact absurd hA (bare_marks_have_no_way_round π s (Or.inl h') A)
    · exact absurd hA (bare_marks_have_no_way_round π s (Or.inr h') A)
    · exact a_knock_whose_double_turns_all_over_makes_rings π s h'

end APFSib.RingsFromTheKnock
