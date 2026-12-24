/-
name: APFSib_A_list_of_outputs_with_a_common_knock_is_held_rings_exactly_when_no_reading_but_a_plain_number_stands_still_through_every_hold_and_its_knock_done_twice_is_not_nothing
title: A list of outputs with a common knock is held rings exactly when no reading but a plain number stands still through every hold and its knock done twice is not nothing
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, call 8 tested (Closet sib/Research/Held_rings_tested_2026-12-23), 23 December 2026, 17:45. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 exactly_three_knocks_leave_nothing_standing, on_rings_the_knock_is_a_quarter_turn_no_hold_changes, on_bare_marks_there_is_no_such_turn, on_bare_marks_a_joint_the_separate_questions_miss, held_rings_exactly_when_it_is_one_piece_and_its_knock_has_a_way_round.
note: No saving is claimed for call 8. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_AKnockThatDoesNothingOrTurnsEveryOutputOver
import Theorems.Thm_APFSib_If_no_reading_but_a_plain_number_stands_still_through_every_hold_of_a_list_of_outputs_then_its_common_knock_does_nothing_or_turns_all_over_or_is_the_knock_of_held_rings
import Definitions.Def_APFSib_ARearrangementOfAListOfOutputsAHoldThatGoesWithAKnockAndWhatNoHoldChanges

set_option autoImplicit false

namespace APFSib.RingsFromTheKnock

open APFSib.MobiusOccupant.ContextHoldReach

variable {S : Type*}

theorem bare_in_places (π : Equiv.Perm S) (s : S → Bool) (h : Bare π s) (p q : S) : π p = p ∧ s p = s q := by
  classical
  have base : ∀ p, π p = p := fun p => by
    by_contra hne
    rcases h with h | h
    · have h0 := congrFun (h fun _ => false) p
      have h1 := congrFun (h fun q => decide (q = π p)) p
      simp only [turn, Bool.false_xor, decide_true] at h0 h1
      rw [decide_eq_false (fun h' => hne h'.symm), h0] at h1; exact absurd h1 (by decide)
    · have h0 := h (fun _ => false) p
      have h1 := h (fun q => decide (q = π p)) p
      simp only [turn, Bool.false_xor, decide_true] at h0 h1
      rw [decide_eq_false (fun h' => hne h'.symm), h0] at h1; exact absurd h1 (by decide)
  refine ⟨base p, ?_⟩
  rcases h with h | h
  · have hp := congrFun (h fun _ => false) p
    have hq := congrFun (h fun _ => false) q
    simp only [turn, Bool.false_xor] at hp hq; rw [hp, hq]
  · have hp := h (fun _ => false) p
    have hq := h (fun _ => false) q
    simp only [turn, Bool.false_xor] at hp hq; rw [hp, hq]

/-- With a bare knock every rearrangement is a hold. -/
theorem every_rearrangement_goes_with_a_bare_knock (π : Equiv.Perm S) (s : S → Bool) (h : Bare π s) (ρ : Equiv.Perm S)
    (t : S → Bool) : GoesWith π s ρ t := by
  rw [goes_in_places]
  intro p
  rw [(bare_in_places π s h (ρ p) p).1, (bare_in_places π s h p p).1, (bare_in_places π s h (ρ p) p).2]
  exact ⟨rfl, Bool.xor_comm _ _⟩

/-- **4. Bare marks leave nothing standing either**, and here the reading need not be the same both ways. -/
theorem on_bare_marks_what_no_hold_changes_is_only_a_number [DecidableEq S] (π : Equiv.Perm S) (s : S → Bool) (h : Bare π s)
    (A : S → S → ℝ) (hA : NoHoldChanges π s A) : OnlyANumber A := by
  have hh := fun ρ t => hA ρ t (every_rearrangement_goes_with_a_bare_knock π s h ρ t)
  have cross : ∀ p q, p ≠ q → A p q = 0 := fun p q hpq => by
    have := hh 1 (fun r => decide (r = p)) p q
    simp only [Equiv.Perm.one_apply, decide_true, decide_eq_false (Ne.symm hpq), sg] at this
    norm_num at this; linarith
  by_cases hS : Nonempty S
  · obtain ⟨p0⟩ := hS
    refine ⟨A p0 p0, fun p => ?_, cross⟩
    have := hh (Equiv.swap p0 p) (fun _ => false) p0 p0
    simpa [sg] using this
  · exact ⟨0, fun p => absurd ⟨p⟩ hS, cross⟩

/-- **5. Rings leave nothing standing.** If the knock done twice turns every output over, every reading alike both ways that no
hold changes is only a number. -/
theorem on_rings_what_no_hold_changes_is_only_a_number [DecidableEq S] (π : Equiv.Perm S) (s : S → Bool) (h : TwiceIsOver π s)
    (A : S → S → ℝ) (hs : ∀ p q, A p q = A q p) (hA : NoHoldChanges π s A) : OnlyANumber A := by
  have hp := twice_in_places π s h
  have ne : ∀ p, π p ≠ p := fun p hpp => by
    have := (hp p).2; rw [hpp] at this; revert this; cases s p <;> decide
  -- the knock of the one ring that `i` is on
  have one : ∀ i, GoesWith π s (Equiv.swap i (π i)) (fun r => if r = i ∨ r = π i then s r else false) := fun i => by
    rw [goes_in_places]
    intro p
    by_cases h1 : p = i
    · subst h1; simp [(hp p).1, ne p, Bool.xor_comm]
    · by_cases h2 : p = π i
      · subst h2; simp [(hp i).1]
      · have h3 : π p ≠ i := fun h' => h2 (by rw [← h', (hp p).1])
        have h4 : π p ≠ π i := fun h' => h1 (π.injective h')
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
        simp [h1, h2, h3, h4]
  -- two rings changed over
  have two : ∀ i j, j ≠ i → j ≠ π i → GoesWith π s (Equiv.swap i j * Equiv.swap (π i) (π j))
      (fun r => if r = π i ∨ r = π j then xor (s i) (s j) else false) := fun i j h1 h2 => by
    have h3 : π j ≠ i := fun h' => h2 (by rw [← h', (hp j).1])
    have h4 : π j ≠ π i := fun h' => h1 (π.injective h')
    rw [goes_in_places]
    intro p
    by_cases a : p = i
    · subst a; simp [Equiv.swap_apply_of_ne_of_ne (Ne.symm (ne p)) (Ne.symm h3), Ne.symm (ne p), Ne.symm h3,
        Equiv.swap_apply_of_ne_of_ne h3 (ne j)]
      cases s p <;> cases s j <;> rfl
    · by_cases b : p = j
      · subst b; simp [Equiv.swap_apply_of_ne_of_ne h2 (Ne.symm (ne p)), h2, Ne.symm (ne p),
          Equiv.swap_apply_of_ne_of_ne (ne i) (Ne.symm h2)]
      · by_cases c : p = π i
        · subst c; simp [Equiv.swap_apply_of_ne_of_ne h3 (ne j), (hp i).1, (hp j).1, (hp j).2,
            Equiv.swap_apply_of_ne_of_ne (Ne.symm (ne i)) (Ne.symm h3), Ne.symm (ne i), Ne.symm h3, (hp i).2]
          cases s i <;> cases s j <;> rfl
        · by_cases d : p = π j
          · subst d; simp [Equiv.swap_apply_of_ne_of_ne (ne i) (Ne.symm h2), (hp i).1, (hp j).1, (hp j).2,
              Equiv.swap_apply_of_ne_of_ne h2 (Ne.symm (ne j)), h2, Ne.symm (ne j), (hp i).2]
          · have a' : π p ≠ π i := fun h' => a (π.injective h')
            have b' : π p ≠ π j := fun h' => b (π.injective h')
            have c' : π p ≠ i := fun h' => c (by rw [← h', (hp p).1])
            have d' : π p ≠ j := fun h' => d (by rw [← h', (hp p).1])
            simp [Equiv.swap_apply_of_ne_of_ne c d, Equiv.swap_apply_of_ne_of_ne a b,
              Equiv.swap_apply_of_ne_of_ne a' b', Equiv.swap_apply_of_ne_of_ne c' d', c, d, a', b']
  have cross : ∀ p q, p ≠ q → A p q = 0 := fun p q hpq => by
    by_cases hq : q = π p
    · subst hq
      have := hA _ _ (one p) p (π p)
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, true_or, or_true, if_true, (hp p).2, sg_not] at this
      have h2 := sg_mul_self (s p)
      rw [hs (π p) p] at this; nlinarith
    · have h1 := hA _ _ (one p) p q
      have h2 := hA _ _ (one p) (π p) q
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (Ne.symm hpq) hq, true_or, or_true,
        if_true, Ne.symm hpq, hq, or_self, if_false, (hp p).2, sg_not] at h1 h2
      have h3 := sg_mul_self (s p)
      have h4 : sg false = 1 := by norm_num [sg]
      rw [h4] at h1 h2; rw [h1] at h2; nlinarith
  by_cases hS : Nonempty S
  · obtain ⟨p0⟩ := hS
    refine ⟨A p0 p0, fun p => ?_, cross⟩
    by_cases h1 : p = p0
    · rw [h1]
    · by_cases h2 : p = π p0
      · subst h2
        have := hA _ _ (one p0) p0 p0
        simp only [Equiv.swap_apply_left, true_or, if_true] at this
        rw [this, sg_mul_self, one_mul]
      · have := hA _ _ (two p0 p h1 h2) p0 p0
        have h3 : π p ≠ p0 := fun h' => h2 (by rw [← h', (hp p).1])
        simp [Equiv.swap_apply_of_ne_of_ne (Ne.symm (ne p0)) (Ne.symm h3), Ne.symm (ne p0), Ne.symm h3, sg] at this
        exact this
  · exact ⟨0, fun p => absurd ⟨p⟩ hS, cross⟩

/-- **6. Exactly three.** Every reading alike both ways that no hold changes is only a number, exactly when the common knock
does nothing, or turns every output over, or done twice turns every output over. -/
theorem exactly_three_knocks_leave_nothing_standing (π : Equiv.Perm S) (s : S → Bool) :
    (∀ A : S → S → ℝ, (∀ p q, A p q = A q p) → NoHoldChanges π s A → OnlyANumber A) ↔
      (∀ o, turn π s o = o) ∨ (∀ o p, turn π s o p = !(o p)) ∨ TwiceIsOver π s := by
  classical
  refine ⟨only_three_knocks π s, fun h A hs hA => ?_⟩
  rcases h with h | h | h
  · exact on_bare_marks_what_no_hold_changes_is_only_a_number π s (Or.inl h) A hA
  · exact on_bare_marks_what_no_hold_changes_is_only_a_number π s (Or.inr h) A hA
  · exact on_rings_what_no_hold_changes_is_only_a_number π s h A hs hA

/-- **7. The quarter turn that goes with everything is there on rings, and not on bare marks.** -/
theorem on_rings_the_knock_is_a_quarter_turn_no_hold_changes [Fintype S] [DecidableEq S] (π : Equiv.Perm S) (s : S → Bool)
    (h : TwiceIsOver π s) : ∃ J : S → S → ℝ, NoHoldChanges π s J ∧ ∀ p q, ∑ r, J p r * J r q = if p = q then -1 else 0 := by
  have hp := twice_in_places π s h
  refine ⟨fun p q => if π p = q then sg (s p) else 0, fun ρ t hg p q => ?_, fun p q => ?_⟩
  · rw [goes_in_places] at hg
    show (if π (ρ p) = ρ q then sg (s (ρ p)) else 0) = sg (t p) * sg (t q) * (if π p = q then sg (s p) else 0)
    rw [(hg p).1]
    by_cases hq : π p = q
    · subst hq
      have := congrArg sg (hg p).2
      rw [sg_xor, sg_xor] at this
      simp only [if_true]
      calc sg (s (ρ p)) = sg (s (ρ p)) * sg (t p) * sg (t p) := by rw [mul_assoc, sg_mul_self, mul_one]
        _ = _ := by rw [this]; ring
    · rw [if_neg (fun h' => hq (ρ.injective h')), if_neg hq, mul_zero]
  · show ∑ r, (if π p = r then sg (s p) else 0) * (if π r = q then sg (s r) else 0) = if p = q then -1 else 0
    rw [Finset.sum_eq_single (π p) (fun r _ hr => by rw [if_neg (Ne.symm hr), zero_mul]) (fun h' => absurd (Finset.mem_univ _) h')]
    rw [if_pos rfl, (hp p).1, (hp p).2, sg_not]
    by_cases hq : p = q
    · rw [if_pos hq, if_pos hq]; linarith [sg_mul_self (s p)]
    · rw [if_neg hq, if_neg hq, mul_zero]

theorem on_bare_marks_there_is_no_such_turn [Fintype S] [Nonempty S] (π : Equiv.Perm S) (s : S → Bool) (h : Bare π s) :
    ¬ ∃ J : S → S → ℝ, NoHoldChanges π s J ∧ ∀ p, ∑ r, J p r * J r p = -1 := by
  classical
  rintro ⟨J, hJ, h2⟩
  obtain ⟨c, hc, h0⟩ := on_bare_marks_what_no_hold_changes_is_only_a_number π s h J hJ
  obtain ⟨p⟩ := ‹Nonempty S›
  have := h2 p
  rw [Finset.sum_eq_single p (fun r _ hr => by rw [h0 p r (Ne.symm hr), zero_mul]) (fun h' => absurd (Finset.mem_univ _) h'),
    hc p] at this
  nlinarith [mul_self_nonneg c]

/-- **8. On bare marks two members can hold together what no two separate questions show.** Two marks and two marks: a joint
reading, alike both ways and not nothing, that every pair of separate questions, each alike both ways, reads as nothing. -/
theorem on_bare_marks_a_joint_the_separate_questions_miss : ∃ A : Fin 2 × Fin 2 → Fin 2 × Fin 2 → ℝ,
    (∀ x y, A x y = A y x) ∧ (∃ x y, A x y ≠ 0) ∧ ∀ B C : Fin 2 → Fin 2 → ℝ, (∀ p q, B p q = B q p) → (∀ p q, C p q = C q p) →
      ∑ x, ∑ y, A x y * (B x.1 y.1 * C x.2 y.2) = 0 := by
  let e : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![-1, 0]]
  refine ⟨fun x y => e x.1 y.1 * e x.2 y.2, ?_, ⟨(0, 0), (1, 1), by norm_num [e]⟩, fun B C hB hC => ?_⟩
  · rintro ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> norm_num [e]
  · simp only [Fintype.sum_prod_type, Fin.sum_univ_two, e, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hB 1 0, hC 1 0]; ring

/-- **9. What "a context is held rings" says.** For a list of outputs with a common knock, it says exactly two things. The context
is one piece: every reading alike both ways that no hold changes is only a number. And its knock has a way round: done twice
it is not back where it began, so it can be told from its own walk back. -/
theorem held_rings_exactly_when_it_is_one_piece_and_its_knock_has_a_way_round [Fintype S] [Nonempty S] (π : Equiv.Perm S)
    (s : S → Bool) :
    (∃ (n : ℕ) (e : S ≃ Fin n × Bool), ∀ o : Outs n, turn π s (o ∘ e) = cknock o ∘ e) ↔
      (∀ A : S → S → ℝ, (∀ p q, A p q = A q p) → NoHoldChanges π s A → OnlyANumber A) ∧ ∃ o, turn π s (turn π s o) ≠ o := by
  classical
  constructor
  · rintro ⟨n, e, h⟩
    have twice : TwiceIsOver π s := fun o p => by
      have ho : o = (o ∘ e.symm) ∘ e := by funext q; simp
      rw [ho, h, h]
      exact the_rings_knock_done_twice_turns_all_over _ _
    refine ⟨fun A hs hA => on_rings_what_no_hold_changes_is_only_a_number π s twice A hs hA, fun _ => false, fun h' => ?_⟩
    obtain ⟨p⟩ := ‹Nonempty S›
    have h1 := twice (fun _ => false) p
    rw [h'] at h1; simp at h1
  · rintro ⟨h, o, ho⟩
    rcases only_three_knocks π s h with h' | h' | h'
    · exact absurd (by rw [h', h']) ho
    · refine absurd ?_ ho
      funext p; rw [h', h', Bool.not_not]
    · exact a_knock_whose_double_turns_all_over_makes_rings π s h'

/-- Each of the two is needed: bare marks are one piece with no way round, -/
theorem bare_marks_are_one_piece_with_no_way_round : ∃ (π : Equiv.Perm (Fin 1)) (s : Fin 1 → Bool),
    (∀ A : Fin 1 → Fin 1 → ℝ, (∀ p q, A p q = A q p) → NoHoldChanges π s A → OnlyANumber A) ∧
      (∃ o, turn π s o ≠ o) ∧ ∀ o, turn π s (turn π s o) = o :=
  ⟨1, fun _ => true, fun A _ hA => on_bare_marks_what_no_hold_changes_is_only_a_number _ _ (Or.inr fun o p => by simp [turn]) A hA,
    ⟨fun _ => false, fun h => absurd (congrFun h 0) (by decide)⟩, fun o => by funext p; simp [turn]⟩

/-- and a knock that goes round three outputs has a way round and is not one piece. -/
theorem three_in_a_round_have_a_way_round_and_are_not_one_piece : ∃ (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool),
    (∃ o, turn π s (turn π s o) ≠ o) ∧
      ∃ A : Fin 3 → Fin 3 → ℝ, (∀ p q, A p q = A q p) ∧ NoHoldChanges π s A ∧ ¬ OnlyANumber A := by
  refine ⟨finRotate 3, fun _ => false, ⟨![true, false, false], fun h => absurd (congrFun h 0) (by decide)⟩, ?_⟩
  refine ⟨_, (no_hold_changes_the_knock_and_back _ _).2, (no_hold_changes_the_knock_and_back _ _).1, ?_⟩
  rintro ⟨c, -, h0⟩
  have := h0 0 1 (by decide)
  have h1 : (finRotate 3) 0 = (1 : Fin 3) := by decide
  have h2 : (finRotate 3) 1 = (2 : Fin 3) := by decide
  simp [knockAndBack, h1, h2, sg] at this

end APFSib.RingsFromTheKnock
