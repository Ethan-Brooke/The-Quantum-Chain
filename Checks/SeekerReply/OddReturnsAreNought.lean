import X42Orbit

set_option autoImplicit false
open APFPaper6 APFPaper6.TurnRule3
open APFOne.TicksBeforePair (site)
open Seeker.Kernel042 Seeker.ClosureTest

namespace APFSib.OddReturnsAreNought

/-- The parity of a place: the sum of its coordinates, modulo two. -/
def par (p : V3) : ℤ := (p.x + p.y + p.z) % 2

theorem par_ahead (k : Fin 3) (p : V3) : par (MarkGrid.ahead k p) = (par p + 1) % 2 := by
  rcases MarkGrid.every_axis k with rfl | rfl | rfl <;> simp only [par, MarkGrid.ahead] <;> omega

theorem par_behind (k : Fin 3) (p : V3) : par (MarkGrid.behind k p) = (par p + 1) % 2 := by
  rcases MarkGrid.every_axis k with rfl | rfl | rfl <;> simp only [par, MarkGrid.behind] <;> omega

theorem iPow_zero_num (n : ZMod 4) : APFSib.Links.iPow n ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  unfold APFSib.Links.iPow
  induction n.val with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [APFSib.Links.iTurn_apply]

/-- 1. **One hop flips the parity of where a field can be nonzero.** -/
theorem a_hop_flips_the_parity (L : APFOne.Quarter.LinksQ) (k : Fin 3) (G : V3 → Num4) (e : ℤ)
    (hG : ∀ p, par p ≠ e → G p = ⟨0, 0, 0, 0⟩) (p : V3) (hp : par p ≠ (e + 1) % 2) (he : e = 0 ∨ e = 1) :
    hop L k G p = ⟨0, 0, 0, 0⟩ := by
  have hb : G (MarkGrid.behind k p) = ⟨0, 0, 0, 0⟩ := hG _ (by rw [par_behind]; have := Int.emod_two_eq_zero_or_one (p.x+p.y+p.z); simp only [par] at hp ⊢; omega)
  have ha : G (MarkGrid.ahead k p) = ⟨0, 0, 0, 0⟩ := hG _ (by rw [par_ahead]; have := Int.emod_two_eq_zero_or_one (p.x+p.y+p.z); simp only [par] at hp ⊢; omega)
  simp only [hop, APFSib.Links.tickThrough, hb, ha]
  simp [MarkWorld.relay, iPow_zero_num, APFSib.Links.trueFrom]

/-- 2. **After `n` hops from a field held at one place of even parity, the field is nought at every place whose
parity is not that of `n`.** -/
theorem after_n_hops_the_field_lives_on_parity_n (F : V3 → Num4) (hF : ∀ p, par p ≠ 0 → F p = ⟨0, 0, 0, 0⟩)
    (n : ℕ) : ∀ p, par p ≠ (n : ℤ) % 2 → fly42 F n p = ⟨0, 0, 0, 0⟩ := by
  induction n with
  | zero => exact hF
  | succ m ih =>
    intro p hp
    simp only [fly42]
    refine a_hop_flips_the_parity Seeker.Tube038.T _ _ ((m : ℤ) % 2) ih p ?_ (Int.emod_two_eq_zero_or_one _)
    push_cast at hp
    have := Int.emod_two_eq_zero_or_one (m : ℤ)
    omega

theorem site_par : par site = 0 := rfl

/-- 3. **At an odd number of hops both flights are nought at the site, so the return there is the zero matrix.**
In particular at every odd multiple of three. -/
theorem odd_hops_leave_nothing_at_the_site (n : ℕ) (hn : n % 2 = 1) :
    up42 n site = ⟨0, 0, 0, 0⟩ ∧ down42 n site = ⟨0, 0, 0, 0⟩ := by
  have hpar : par site ≠ (n : ℤ) % 2 := by rw [site_par]; omega
  have hN : ∀ p, par p ≠ 0 → Seeker.Return.north p = ⟨0, 0, 0, 0⟩ := by
    intro p hp; simp only [Seeker.Return.north, MarkGrid.onlyAt]; split_ifs with h
    · subst h; exact absurd site_par hp
    · rfl
  have hS : ∀ p, par p ≠ 0 → Seeker.Return.south p = ⟨0, 0, 0, 0⟩ := by
    intro p hp; simp only [Seeker.Return.south, MarkGrid.onlyAt]; split_ifs with h
    · subst h; exact absurd site_par hp
    · rfl
  exact ⟨after_n_hops_the_field_lives_on_parity_n _ hN n site hpar,
    after_n_hops_the_field_lives_on_parity_n _ hS n site hpar⟩

end APFSib.OddReturnsAreNought
