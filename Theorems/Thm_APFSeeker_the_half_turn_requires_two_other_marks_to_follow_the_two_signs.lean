/-
APF Foundation Ledger — private research, Seeker 189
name: APFSeeker_the_half_turn_requires_two_other_marks_to_follow_the_two_signs
title: The two opposite sign histories are carried by separate marks
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Row 1539 and the action on the four states in the half-turn clause. The update drawing is left unspecified.
statement: Every two-sign quarter-cycle with the stated half-turn permutation has distinct complementary positions. A sign-only step is never the complete next held state.
-/
import Theorems.Thm_APFOne_two_marks_read_the_held_states_in_quarter_turns_exactly_when_the_knock_turns_their_pair_a_quarter_so_B_Q_and_the_halving_mark_are_the_knock_read_as_i

set_option autoImplicit false

namespace Seeker.Sign189
open APFSib.EightMarks (ReadByTwo QuarterTurns)
open APFOne.TheRingsConditions


/-- Orientation can be specified at one edge of the four-cycle. -/
theorem signLaw {n : ℕ} (h : Fin 4 → Fin n → Bool) (p q : Fin n)
    (b : ReadByTwo h p q) (r : QuarterTurns h p q)
    (sense : h 1 q = h 0 p) :
    ∀ c, h (c+1) p = !(h c q) ∧ h (c+1) q = h c p := by
  rcases (two_marks_read_in_quarter_turns_iff_the_knock_turns_their_pair_a_quarter
    h p q).mp ⟨b,r⟩ with back | front
  · have clash : h 0 p = !(h 0 p) := sense.symm.trans (back 0).2
    cases e : h 0 p <;> simp [e] at clash
  · exact front

theorem others {n : ℕ} (h : Fin 4 → Fin n → Bool) (p q : Fin n)
    (b : ReadByTwo h p q) (r : QuarterTurns h p q)
    (σ : Equiv.Perm (Fin n)) (s : ∀ c i, h (c+2) (σ i) = h c i) :
    σ p ≠ p ∧ σ p ≠ q ∧ σ q ≠ p ∧ σ q ≠ q ∧ σ p ≠ σ q ∧
    ∀ c, h c (σ p) = !(h c p) ∧ h c (σ q) = !(h c q) := by
  let x := fun c => (h c p,h c q)
  have both := two_quarter_turns_turn_both_over x
    ((two_marks_read_in_quarter_turns_iff_the_knock_turns_their_pair_a_quarter
      h p q).mp ⟨b,r⟩)
  have atEach (c : Fin 4) : h c (σ p) = !(h c p) ∧ h c (σ q) = !(h c q) := by
    have e : c+2+2 = c := by revert c; decide
    have left := s (c+2) p
    have right := s (c+2) q
    rw [e] at left right
    exact ⟨left.trans (both c).1,right.trans (both c).2⟩
  have full : ∀ y : Fin 4 → Bool × Bool,
      (∀ a d, a ≠ d → y a ≠ y d) → ∃ c, y c = (false,false) := by decide +kernel
  obtain ⟨c,eq⟩ := full x b.2
  have hp : h c p = false := congrArg Prod.fst eq
  have hq : h c q = false := congrArg Prod.snd eq
  obtain ⟨l,t⟩ := atEach c
  rw [hp] at l
  rw [hq] at t
  refine ⟨?_,?_,?_,?_,σ.injective.ne b.1,atEach⟩
  · intro same
    rw [same,hp] at l
    exact Bool.noConfusion l
  · intro same
    rw [same,hq] at l
    exact Bool.noConfusion l
  · intro same
    rw [same,hp] at t
    exact Bool.noConfusion t
  · intro same
    rw [same,hq] at t
    exact Bool.noConfusion t

theorem compensation {n : ℕ} (h : Fin 4 → Fin n → Bool) (p q : Fin n)
    (b : ReadByTwo h p q) (r : QuarterTurns h p q)
    (σ : Equiv.Perm (Fin n)) (s : ∀ c i, h (c+2) (σ i) = h c i) (c : Fin 4) :
    ∃ i j, (i = p ∨ i = q) ∧ j ≠ p ∧ j ≠ q ∧ h (c+1) i ≠ h c i ∧
      h (c+1) j = h c i ∧ h c j = h (c+1) i := by
  obtain ⟨pp,pq,qp,qq,_,opp⟩ := others h p q b r σ s
  have rev : ∀ a d : Bool, a ≠ d → (!a) = d ∧ (!d) = a := by decide
  by_cases change : h (c+1) p = h c p
  · have ch : h (c+1) q ≠ h c q := by
      intro f
      apply b.2 (c+1) c ((by decide : ∀ k : Fin 4, k+1 ≠ k) c)
      exact Prod.ext change f
    exact ⟨q,σ q,Or.inr rfl,qp,qq,ch,((opp _).2.trans (rev _ _ ch).1),
      (opp _).2.trans (rev _ _ ch).2⟩
  · exact ⟨p,σ p,Or.inl rfl,pp,pq,change,((opp _).1.trans (rev _ _ change).1),
      (opp _).1.trans (rev _ _ change).2⟩

end Seeker.Sign189
