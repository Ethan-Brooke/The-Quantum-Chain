/-
name: APFSib_If_no_reading_but_a_plain_number_stands_still_through_every_hold_of_a_list_of_outputs_then_its_common_knock_does_nothing_or_turns_all_over_or_is_the_knock_of_held_rings
title: If no reading but a plain number stands still through every hold of a list of outputs then its common knock does nothing or turns all over or is the knock of held rings
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, call 8 tested (Closet sib/Research/Held_rings_tested_2026-12-23), 23 December 2026, 17:45. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 turn_is_rearr, a_knock_whose_double_turns_all_over_makes_rings, the_rings_knock_done_twice_turns_all_over, only_three_knocks, held_rings_or_a_knock_that_does_nothing_more.
note: That a context is one piece in this sense is a premise, and is not installed. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_ARearrangementOfAListOfOutputsAHoldThatGoesWithAKnockAndWhatNoHoldChanges

set_option autoImplicit false

namespace APFSib.RingsFromTheKnock

open APFSib.MobiusOccupant.ContextHoldReach

variable {S : Type*}

/-- On the outputs of `n` rings this is the tree's `rearr`. -/
theorem turn_is_rearr {n : ℕ} (π : Equiv.Perm (Fin n × Bool)) (s : Fin n × Bool → Bool) : turn π s = rearr π s := rfl

theorem twice_in_places (π : Equiv.Perm S) (s : S → Bool) (h : TwiceIsOver π s) (p : S) :
    π (π p) = p ∧ s (π p) = !(s p) := by
  classical
  have h0 := h (fun _ => false) p
  have h1 := h (fun q => decide (q = p)) p
  simp only [turn, Bool.false_xor, Bool.not_false, decide_true, Bool.not_true] at h0 h1
  refine ⟨?_, ?_⟩
  · by_contra hne
    rw [decide_eq_false hne, Bool.false_xor] at h1
    rw [h0] at h1; exact absurd h1 (by decide)
  · revert h0; cases s (π p) <;> cases s p <;> decide

/-- **1. Rings from the knock.** If a context is a list of outputs, and its common knock done twice turns every output
over, then the outputs fall in pairs on which the knock is the ring's: the context is held rings. -/
theorem a_knock_whose_double_turns_all_over_makes_rings [Fintype S] (π : Equiv.Perm S) (s : S → Bool)
    (h : TwiceIsOver π s) :
    ∃ (n : ℕ) (e : S ≃ Fin n × Bool), ∀ o : Outs n, turn π s (o ∘ e) = cknock o ∘ e := by
  classical
  have hp := twice_in_places π s h
  let R := {p : S // s p = true}
  let f : S → R × Bool := fun p => if hs : s p = true then (⟨p, hs⟩, false) else
    (⟨π p, by rw [(hp p).2]; simpa using hs⟩, true)
  let g : R × Bool → S := fun x => if x.2 then π x.1.1 else x.1.1
  have fg : ∀ x, f (g x) = x := by
    rintro ⟨⟨p, hs⟩, b⟩
    cases b
    · simp [f, g, hs]
    · have h1 : s (π p) = false := by rw [(hp p).2, hs]; rfl
      simp [f, g, h1, (hp p).1]
  have gf : ∀ p, g (f p) = p := by
    intro p
    by_cases hs : s p = true
    · simp [f, g, hs]
    · simp [f, g, hs, (hp p).1]
  let e0 : S ≃ R × Bool := ⟨f, g, gf, fg⟩
  let r : R ≃ Fin (Fintype.card R) := Fintype.equivFin R
  refine ⟨Fintype.card R, e0.trans (r.prodCongr (Equiv.refl Bool)), fun o => ?_⟩
  funext p
  by_cases hs : s p = true
  · have h1 : s (π p) = false := by rw [(hp p).2, hs]; rfl
    simp [turn, cknock, e0, f, hs, h1, (hp p).1]
  · have h1 : s (π p) = true := by rw [(hp p).2]; simpa using hs
    simp [turn, cknock, e0, f, hs, h1]

/-- And the rings' own knock is such a knock: the two say the same. -/
theorem the_rings_knock_done_twice_turns_all_over {n : ℕ} (o : Outs n) (p : Fin n × Bool) :
    cknock (cknock o) p = !(o p) := by
  obtain ⟨r, b⟩ := p
  cases b <;> simp [cknock]

theorem sg_mul_self (b : Bool) : sg b * sg b = 1 := by cases b <;> norm_num [sg]

theorem sg_ne (b : Bool) : sg b ≠ 0 := by cases b <;> norm_num [sg]

theorem sg_not (b : Bool) : sg (!b) = -sg b := by cases b <;> norm_num [sg]

theorem sg_xor (a b : Bool) : sg (xor a b) = sg a * sg b := by cases a <;> cases b <;> norm_num [sg]

theorem sg_inj {a b : Bool} (h : sg a = sg b) : a = b := by
  revert h; cases a <;> cases b <;> norm_num [sg]

theorem goes_in_places (π : Equiv.Perm S) (s : S → Bool) (ρ : Equiv.Perm S) (t : S → Bool) :
    GoesWith π s ρ t ↔ ∀ p, π (ρ p) = ρ (π p) ∧ xor (s (ρ p)) (t p) = xor (t (π p)) (s p) := by
  classical
  constructor
  · intro h p
    have h0 := congrFun (h fun _ => false) p
    have h1 := congrFun (h fun q => decide (q = π (ρ p))) p
    simp only [turn, Bool.false_xor, decide_true] at h0 h1
    refine ⟨?_, h0⟩
    by_contra hne
    rw [decide_eq_false (fun h' => hne h'.symm)] at h1
    revert h0 h1
    cases s (ρ p) <;> cases t p <;> cases t (π p) <;> cases s p <;> decide
  · intro h o
    funext p
    obtain ⟨h1, h2⟩ := h p
    simp only [turn]
    rw [Bool.xor_assoc, h2, h1, Bool.xor_assoc]

theorem no_hold_changes_the_knock_and_back [DecidableEq S] (π : Equiv.Perm S) (s : S → Bool) :
    NoHoldChanges π s (knockAndBack π s) ∧ ∀ p q, knockAndBack π s p q = knockAndBack π s q p := by
  refine ⟨fun ρ t h p q => ?_, fun p q => add_comm _ _⟩
  rw [goes_in_places] at h
  have key : ∀ p q, (if π (ρ p) = ρ q then sg (s (ρ p)) else 0) = sg (t p) * sg (t q) * (if π p = q then sg (s p) else 0) := by
    intro p q
    rw [(h p).1]
    by_cases hq : π p = q
    · subst hq
      have := congrArg sg (h p).2
      rw [sg_xor, sg_xor] at this
      simp only [if_true]
      calc sg (s (ρ p)) = sg (s (ρ p)) * sg (t p) * sg (t p) := by rw [mul_assoc, sg_mul_self, mul_one]
        _ = _ := by rw [this]; ring
    · rw [if_neg (fun h' => hq (ρ.injective h')), if_neg hq, mul_zero]
  unfold knockAndBack
  rw [key p q, key q p]; ring

/-- **2. Only three knocks leave nothing standing.** If every reading that no hold changes is only a number, then the common
knock does nothing, or turns every output over, or is the rings' knock: done twice it turns every output over. -/
theorem only_three_knocks (π : Equiv.Perm S) (s : S → Bool)
    (h : ∀ A : S → S → ℝ, (∀ p q, A p q = A q p) → NoHoldChanges π s A → OnlyANumber A) :
    (∀ o, turn π s o = o) ∨ (∀ o p, turn π s o p = !(o p)) ∨ TwiceIsOver π s := by
  classical
  obtain ⟨c, hc, h0⟩ := h _ (no_hold_changes_the_knock_and_back π s).2 (no_hold_changes_the_knock_and_back π s).1
  have fixed : ∀ p, π p = p → c = 2 * sg (s p) := fun p hp => by
    rw [← hc p, knockAndBack, if_pos hp]; ring
  have moved : ∀ p, π p ≠ p → c = 0 ∧ π (π p) = p ∧ s (π p) = !(s p) := fun p hp => by
    have h1 := hc p
    have h2 := h0 p (π p) (Ne.symm hp)
    rw [knockAndBack, if_neg hp] at h1
    rw [knockAndBack, if_pos rfl] at h2
    by_cases hb : π (π p) = p
    · rw [if_pos hb] at h2
      refine ⟨by linarith, hb, sg_inj ?_⟩
      rw [sg_not]; linarith
    · rw [if_neg hb, add_zero] at h2; exact absurd h2 (sg_ne _)
  by_cases hall : ∀ p, π p ≠ p
  · right; right
    intro o p
    obtain ⟨-, h1, h2⟩ := moved p (hall p)
    simp only [turn, h1, h2]
    cases o p <;> cases s p <;> rfl
  · push Not at hall
    obtain ⟨p0, hp0⟩ := hall
    have all : ∀ p, π p = p ∧ s p = s p0 := fun p => by
      have hp : π p = p := by
        by_contra hne
        have h1 := (moved p hne).1
        have h2 := fixed p0 hp0
        rw [h1] at h2
        exact sg_ne (s p0) (by linarith)
      exact ⟨hp, sg_inj (by linarith [fixed p hp, fixed p0 hp0])⟩
    cases hs : s p0
    · left; intro o; funext p; simp [turn, (all p).1, (all p).2, hs]
    · right; left; intro o p; simp [turn, (all p).1, (all p).2, hs]

/-- **3. So the context is held rings, unless its knock does nothing or only turns every output over.** -/
theorem held_rings_or_a_knock_that_does_nothing_more [Fintype S] (π : Equiv.Perm S) (s : S → Bool)
    (h : ∀ A : S → S → ℝ, (∀ p q, A p q = A q p) → NoHoldChanges π s A → OnlyANumber A)
    (h1 : ∃ o, turn π s o ≠ o) (h2 : ∃ o p, turn π s o p ≠ !(o p)) :
    ∃ (n : ℕ) (e : S ≃ Fin n × Bool), ∀ o : Outs n, turn π s (o ∘ e) = cknock o ∘ e := by
  rcases only_three_knocks π s h with h' | h' | h'
  · obtain ⟨o, ho⟩ := h1; exact absurd (h' o) ho
  · obtain ⟨o, p, ho⟩ := h2; exact absurd (h' o p) ho
  · exact a_knock_whose_double_turns_all_over_makes_rings π s h'

end APFSib.RingsFromTheKnock
