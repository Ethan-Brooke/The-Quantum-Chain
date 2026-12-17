/-
APF Foundation Ledger — private research, Seeker 206
name: APFSeeker_the_only_rest_terms_with_even_square_exchange_the_two_hands_by_scalar_amounts
title: Even squares leave two unconstrained scalar exchanges and no term inside either hand
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 194, Sib's E4 half turn and Builder pass 760 on the two hands.
statement: Even squares leave two unconstrained scalar exchanges and no term inside either hand. The physical application uses the supplied original receiver only. The matrix conditions are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_an_even_square_at_opposite_momenta_forces_the_rest_term_to_anticommute_with_each_axis
import Theorems.Thm_APFSeeker_every_two_by_two_map_that_reverses_all_three_axes_vanishes_and_every_map_that_preserves_them_is_scalar

set_option autoImplicit false

namespace Seeker.Mass206

open APFOne.DiracWalk Matrix
open scoped ComplexConjugate

theorem onlyMix (M : M4) (h : AxisEven M) : ∃ b c : ℂ, M = blockMix b c := by
  rw [← fromBlocks_toBlocks M] at h ⊢
  obtain ⟨p,q,r,s⟩ := blockConstraints _ _ _ _ _ h.1
  obtain ⟨p',_,_,s'⟩ := blockConstraints _ _ _ _ _ h.2.1
  obtain ⟨p'',q'',r'',s''⟩ := blockConstraints _ _ _ _ _ h.2.2
  exact ⟨_,_,fromBlocks_inj.mpr ⟨reverse _ p p' p'',preserve _ q q'',
    preserve _ r r'',reverse _ s s' s''⟩⟩

theorem mixEven (b c : ℂ) (G : M2) : EvenSquare (blockMix b c) (alphaM G) := by
  rw [oppositeMomenta]
  simp [alphaM,blockMix,fromBlocks_multiply,fromBlocks_neg]

theorem exactMix (M : M4) : AxisEven M ↔ ∃ b c : ℂ, M = blockMix b c := by
  refine ⟨onlyMix M,?_⟩
  rintro ⟨b,c,rfl⟩
  exact ⟨mixEven b c _,mixEven b c _,mixEven b c _⟩

theorem action (b c : ℂ) (v : Spinor) :
    blockMix b c *ᵥ twin v = split ((-b) • v) (c • v) := by
  rw [blockMix,fromBlocks_mulVec]
  change split (0 *ᵥ v + (b • (1 : M2)) *ᵥ (-v))
    ((c • (1 : M2)) *ᵥ v + 0 *ᵥ (-v)) = _
  simp [Matrix.smul_mulVec]

end Seeker.Mass206
