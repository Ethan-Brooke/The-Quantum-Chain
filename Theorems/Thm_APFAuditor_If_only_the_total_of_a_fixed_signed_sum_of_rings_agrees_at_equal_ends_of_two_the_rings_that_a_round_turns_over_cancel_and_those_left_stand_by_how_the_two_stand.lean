/-
name: APFAuditor_If_only_the_total_of_a_fixed_signed_sum_of_rings_agrees_at_equal_ends_of_two_the_rings_that_a_round_turns_over_cancel_and_those_left_stand_by_how_the_two_stand
title: If only the total of a fixed signed sum of rings agrees at equal ends of two, the rings that a round turns over cancel, and those left stand by how the two stand
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 300 (Closet auditor/300), 23 December 2026, 13:21, her answer to Sib 670; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. appendPos, reach, home: runs of steps of either of two, and the way there and back.
 2. next, transport, descent, between: a ring that rests or goes one on, with its input fixed by the pair.
 3. cancel, trim: go round first and then on, and add the two readings.
note: The weights are fixed and signed, and each ring's input is fixed by how the two stand. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_RunsOfStepsOfEitherOfTwoAndRingsThatFollowThem
import Theorems.Thm_APFSib_the_ring_of_eight_marks_goes_one_way_round_when_what_it_is_given_is_crossed_so_given_a_form_of_how_two_stand_it_is_such_a_ring_and_three_crossings_are_one_step_back
import Definitions.Def_APFSib_TheRingOfEightMarksGivenAFormOfHowTwoStand

set_option autoImplicit false

namespace APFAuditor.Paths300

open APFSib.PutTogether APFSib.ThisIsAdditivity APFSib.Proposition

theorem appendPos (w p : Hist) : pos (w ++ p) = travel w (pos p) := by
  induction w with
  | nil => rfl
  | cons b w ih => exact congrArg (step b) ih

theorem reach : ∀ v : Pair, pos (go v) = v := by decide

theorem home : ∀ v : Pair, travel (back v) v = (rest,rest) := by decide

variable {z : Hist → Stand}

theorem next (d : Direct z) (b : Bool) (p q : Hist) (e : pos p = pos q) :
    (z p = z q → z (b::p) = z (b::q)) ∧
    (z p ≠ z q → z (b::p) = reverse (z (b::q))) := by
  have h : ∀ x y a c : Stand, (a = x ∨ a = knock x) → (c = y ∨ c = knock y) →
      bit x = bit y → bit a = bit c → (x = y → a = c) ∧ (x ≠ y → a = reverse c) := by
    intro x y a c
    rintro (ha|ha) (hc|hc) <;> subst a <;> subst c <;> revert x y <;> decide
  exact h _ _ _ _ (d.once b p) (d.once b q) (d.drive p q e)
    (d.drive (b::p) (b::q) (congrArg (step b) e))

theorem transport (d : Direct z) (p q : Hist) (e : pos p = pos q) (w : Hist) :
    z (w ++ p) = if z p = z q then z (w ++ q) else reverse (z (w ++ q)) := by
  induction w with
  | nil =>
    have h : ∀ x y : Stand, bit x = bit y → x ≠ y → x = reverse y := by decide
    split
    · assumption
    · exact h _ _ (d.drive p q e) (by assumption)
  | cons b w ih =>
    have h := next d b (w++p) (w++q) (by rw [appendPos,appendPos,e])
    by_cases a : z p = z q
    · rw [if_pos a] at ih ⊢
      exact h.1 ih
    · rw [if_neg a] at ih ⊢
      have k : ∀ x : Stand, reverse x ≠ x := by decide
      exact h.2 (by rw [ih]; exact k _)

theorem descent (d : Direct z) (s : Stable z) (p q : Hist) (e : pos p = pos q) : z p = z q := by
  let w := back (pos p)
  have a := s (w++p) (by rw [appendPos]; exact home _)
  have b := s (w++q) (by rw [appendPos,← e]; exact home _)
  by_contra ne
  have t := transport d p q e w
  rw [if_neg ne,a,b] at t
  exact (by decide : ∀ x : Stand, x ≠ reverse x) _ t

theorem between (d : Direct z) (s : Stable z) : Between (chart z) := by
  constructor
  · intro x y
    have e := descent d s (go (knock x,y)) (true::go (x,y)) (by
      rw [reach]; change _ = step true (pos (go (x,y))); rw [reach]; rfl)
    unfold chart
    rw [e]
    exact d.once true _
  · intro x y
    have e := descent d s (go (x,knock y)) (false::go (x,y)) (by
      rw [reach]; change _ = step false (pos (go (x,y))); rw [reach]; rfl)
    unfold chart
    rw [e]
    exact d.once false _

variable {n : ℕ} (w : Fin n → GaussianInt) (r : Fin n → Hist → Stand)

/-- Prefixing a return loop and adding the two readings cancels exactly
the summands which change sign on that loop. -/
theorem cancel (d : ∀ i, Direct (r i)) (S : Finset (Fin n)) (p : Hist)
    (hp : pos p = (rest,rest)) (h : Hist) :
    total w r S h + total w r S (h++p) =
    total w r (S.filter fun i => r i p = r i []) h + total w r (S.filter fun i => r i p = r i []) h := by
  unfold total
  rw [Finset.sum_filter,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have t := transport (d i) p [] hp h
  rw [List.append_nil] at t
  rw [t]
  by_cases c : r i p = r i []
  · simp only [if_pos c]
  · simp [c,num_reverse]

theorem trim (d : ∀ i, Direct (r i)) (J : Pair → GaussianInt) (S : Finset (Fin n))
    (e : ∀ h, total w r S h = J (pos h)) :
    ∃ T : Finset (Fin n), (∀ i ∈ T, Stable (r i)) ∧ ∀ h, total w r T h = J (pos h) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases good : ∀ i ∈ S, Stable (r i)
    · exact ⟨S,good,e⟩
    push Not at good
    obtain ⟨i,hi,unstable⟩ := good
    unfold Stable at unstable
    push Not at unstable
    obtain ⟨p,hp,ne⟩ := unstable
    let T := S.filter fun j => r j p = r j []
    have sub : T ⊂ S :=
      ⟨Finset.filter_subset _ _,fun h => ne (Finset.mem_filter.mp (h hi)).2⟩
    apply ih T sub
    intro h
    have a := cancel w r d S p hp h
    rw [e,e,appendPos,hp] at a
    change J (pos h) + J (pos h) = total w r T h + total w r T h at a
    rw [← two_mul, ← two_mul] at a
    exact mul_left_cancel₀ (by decide : (2 : GaussianInt) ≠ 0) a.symm

end APFAuditor.Paths300
