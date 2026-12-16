/-
APF Foundation Ledger — private research, Seeker 184
name: APFSeeker_the_only_least_binary_modulator_that_settles_after_every_held_knock_is_E4
title: The only least binary modulator settling from every held start is E4
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib rows 1541, 1563 and the exhaustive four-knock classification. Half-turn symmetry and the hardware and operating conditions are explicit.
statement: Up to renaming, two drawings remain at eight marks. Settling from every fixed start selects E4. Exactly four held pairs suffices too. The sign-reading version needs neither a serial-change axiom nor an assumed number of fixed states.
-/
import Theorems.Thm_APFSeeker_the_extra_state_fails_a_settling_knock_and_E4_always_settles
import Theorems.Thm_APFSeeker_every_binary_eight_with_the_half_turn_is_E4_or_the_extra_state_drawing_if_the_check_passes
import Theorems.Thm_APFSeeker_the_full_search_of_four_knocks_reduces_every_binary_eight_to_two_candidates
import Theorems.Thm_APFOne_read_on_the_signs_of_the_two_parts_of_a_held_number_off_both_axes_the_knock_as_i_gives_B_Q_and_the_halving_mark

set_option autoImplicit false

namespace Seeker.Force184
open APFSib.EightMarks

theorem two (w : Net 8) (hc : binary w) (h : turns w) :
    (∃ τ : Equiv.Perm (Fin 8), relabelNet τ w = e4Net) ∨
    (∃ τ : Equiv.Perm (Fin 8), relabelNet τ w = Extra184.other) := by
  obtain ⟨s,p,q,a,b,r,f⟩ := h
  rcases classify checked w hc s p q a b r f with h' | ⟨σ,he,_⟩
  · exact Or.inl h'
  · exact Or.inr ⟨σ,he⟩

theorem forced (w : Net 8) (hc : binary w) (h : turns w) (hs : settles w) :
    ∃ τ : Equiv.Perm (Fin 8), relabelNet τ w = e4Net := by
  rcases two w hc h with positive | ⟨τ,e⟩
  · exact positive
  · have rest := transport w τ hs
    rw [e] at rest
    exact False.elim (extraFails rest)

theorem forced_of_exactFour (w : Net 8) (hc : binary w)
    (s : Fin 4 → Fin 8 → Bool) (p q : Fin 8) (a : Halves w s)
    (b : ReadByTwo s p q) (r : QuarterTurns s p q) (f : HalfTurn w s)
    (hf : exactlyFour w s) :
    ∃ τ : Equiv.Perm (Fin 8), relabelNet τ w = e4Net :=
  forced w hc ⟨s,p,q,a,b,r,f⟩ (fromFour w s a hf)

theorem minimum_unique {n : ℕ} (w : Net n) (hc : binary w) (h : turns w)
    (hs : settles w)
    (least : ∀ k, ∀ v : Net k, binary v → turns v → settles v → n ≤ k) :
    n = 8 ∧ ∃ (e : n = 8) (τ : Equiv.Perm (Fin 8)), relabelNet τ (e ▸ w) = e4Net := by
  have eq := Nat.le_antisymm (least 8 e4Net possible.2.1 possible.1 possible.2.2) (lower w h)
  subst n
  obtain ⟨τ,r⟩ := forced w hc h hs
  exact ⟨rfl,rfl,τ,r⟩

theorem fromSigns {n : ℕ} (w : Net n) (h : Fin 4 → Fin n → Bool)
    (p q : Fin n) (z : Fin 4 → ℤ × ℤ)
    (hknock : ∀ c : Fin 4, z (c + 1) = (-(z c).2, (z c).1)) (hoff : (z 0).1 ≠ 0 ∧ (z 0).2 ≠ 0)
    (hp : ∀ c, h c p = decide (0 < (z c).1)) (hq : ∀ c, h c q = decide (0 < (z c).2))
    (hold : ∀ c, step w (inputAt c) (h c) = h c)
    (reach : ∀ c, ∃ t, run w (inputAt (c + 1)) (h c) t = h (c + 1))
    (symmetry : HalfTurn w h) (hc : binary w) (hs : settles w)
    (least : ∀ k, ∀ v : Net k, binary v → turns v → settles v → n ≤ k) :
    n = 8 ∧ ∃ (e : n = 8) (τ : Equiv.Perm (Fin 8)), relabelNet τ (e ▸ w) = e4Net := by
  obtain ⟨b,r,d⟩ :=
    APFOne.TheRingsConditions.marks_reading_the_signs_of_the_two_parts_give_B_Q_and_the_halving_mark
      h p q z hknock hoff hp hq
  exact minimum_unique w hc ⟨h,p,q,⟨hold,reach,p,d⟩,b,r,symmetry⟩ hs least

end Seeker.Force184
