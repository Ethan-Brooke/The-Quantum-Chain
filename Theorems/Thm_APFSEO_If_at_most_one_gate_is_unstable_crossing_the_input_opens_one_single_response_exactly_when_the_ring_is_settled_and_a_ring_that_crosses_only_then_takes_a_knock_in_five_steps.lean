/-
name: APFSEO_If_at_most_one_gate_is_unstable_crossing_the_input_opens_one_single_response_exactly_when_the_ring_is_settled_and_a_ring_that_crosses_only_then_takes_a_knock_in_five_steps
title: If at most one gate is unstable, crossing the input opens one single response exactly when the ring is settled, and a ring that crosses only then takes a knock in five steps
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Does a crossing have to wait for the previous one to finish?" (Closet apf-seo/mobius-completion-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. response_iff, no_double_single, crossing_test: read off the present state alone.
 2. forced, in_flight, steps, first_return: the rule that crosses only so leaves no choice, and is settled first at the fifth step.
note: That the ring crosses only so is a premise. An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_OneUnstableGateAndARuleThatCrossesTheInputOnlyWhenOneResponseOpens
import Theorems.Thm_APFSEO_A_test_on_what_comes_out_of_a_paid_service_rules_out_that_both_rings_went_by_one_timing_and_passes_when_they_did_though_passing_names_no_cause
import Definitions.Def_APFSEO_AnOutcomeThatSomeOneTimingGivesOnBothRings

set_option autoImplicit false

namespace CompletionStudy

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open OwnMotion

theorem response_iff (z : St) : uniqueResponse z ↔ single z := by
  constructor
  · rintro ⟨y,⟨hy,ne⟩,only⟩
    have diff : ∃ i, y i ≠ z.2 i := by
      by_contra! e
      exact ne (funext e)
    obtain ⟨i,hi⟩ := diff
    refine ⟨i,fun j => ⟨?_,?_⟩⟩
    · intro d
      let u := fun k => if k = j then eightStep z.1 z.2 k else z.2 k
      have h : change z u := by
        constructor
        · intro k
          unfold u
          split
          · exact Or.inr rfl
          · exact Or.inl rfl
        · intro e
          apply d
          simpa [u] using congrFun e j
      by_contra e
      apply hi
      rw [← only u h]
      exact if_neg (Ne.symm e)
    · rintro rfl
      exact fun e => hi ((hy _).elim id (fun p => p.trans e))
  · rintro ⟨i,h⟩
    exact ⟨_,⟨fun _ => Or.inr rfl,fun e => (h i).mpr rfl (congrFun e i)⟩,
      fun _ e => forced_update h e.1 e.2⟩

theorem no_double_single (z : St) (s : single z) : ¬ single (flip z) := by
  have tab : ∀ a b c d e f g h : Bool,
      ¬ (single (true,![a,b,c,d,e,f,g,h]) ∧ single (false,![a,b,c,d,e,f,g,h])) := by
    decide +kernel
  have k := tab (z.2 0) (z.2 1) (z.2 2) (z.2 3) (z.2 4) (z.2 5) (z.2 6) (z.2 7)
  have e : ![z.2 0,z.2 1,z.2 2,z.2 3,z.2 4,z.2 5,z.2 6,z.2 7] = z.2 := by
    funext i
    fin_cases i <;> rfl
  rw [e] at k
  intro t
  obtain ⟨a,x⟩ := z
  cases a
  · exact k ⟨t,s⟩
  · exact k ⟨s,t⟩

theorem crossing_test (z : St) (h : quietOrSingle z) :
    uniqueResponse (flip z) ↔ held z := by
  rw [response_iff]
  constructor
  · intro e
    exact h.elim id (fun s => absurd e (no_double_single z s))
  · intro e
    exact one_enabled z e 0 (by decide)

theorem forced (z : St) (h : quietOrSingle z) (u : St) :
    optionAt z u ↔ u = tick z := by
  by_cases e : held z
  · rw [tick,if_pos e]
    constructor
    · rintro (⟨_,v,d⟩|⟨rfl,_⟩)
      · exact absurd (quiet e v) d
      · rfl
    · rintro rfl
      exact Or.inr ⟨rfl,(crossing_test z h).mpr e⟩
  · rw [tick,if_neg e]
    obtain ⟨i,b⟩ := h.resolve_left e
    constructor
    · rintro (⟨a,v,d⟩|⟨rfl,w⟩)
      · exact Prod.ext a (forced_update b v d)
      · exact absurd ((crossing_test z h).mp w) e
    · rintro rfl
      exact Or.inl ⟨rfl,fun _ => Or.inr rfl,e⟩

theorem in_flight (z : St) (hz : held z) (k : ℕ) (hk : k ≤ 4) :
    quietOrSingle (pulse k z) ∧ (held (pulse k z) ↔ k = 4) := by
  rcases Nat.eq_or_lt_of_le hk with eq|lt
  · subst k
    have a : held (pulse 4 z) :=
      (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter z hz).1
    exact ⟨Or.inl a,iff_of_true a rfl⟩
  · exact ⟨Or.inr (one_enabled z hz k lt),iff_of_false (before_rest z hz k lt) (by omega)⟩

theorem steps (z : St) (hz : held z) (k : ℕ) (hk : k ≤ 4) :
    tick^[k+1] z = pulse k z := by
  induction k with
  | zero =>
    rw [Function.iterate_one,tick,if_pos hz]
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih (by omega),tick,if_neg (show ¬ held (pulse n z) from before_rest z hz n hk)]
    rfl

theorem first_return (z : St) (hz : held z) :
    tick^[5] z = knock z ∧ ∀ k : ℕ, k < 4 →
      ¬ held (tick^[k+1] z) ∧ ¬ uniqueResponse (flip (tick^[k+1] z)) := by
  refine ⟨steps z hz 4 (by decide),?_⟩
  intro k hk
  rw [steps z hz k (by omega),crossing_test _ (in_flight z hz k (by omega)).1]
  exact ⟨before_rest z hz k hk,before_rest z hz k hk⟩

end CompletionStudy
