/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-28; not gated, not reviewed, not filed in the tree)
name: APFSib_through_any_links_every_word_of_ticks_leaves_weight_two_at_its_far_corner_from_both_numbers_of_the_mirror_pair_so_no_word_of_ticks_cages_and_the_corner_reads_them_alike
title: Through any links, a word of ticks leaves at its far corner, the place moved ahead along every one of its ticks, on the side with the axis, the squared length of the number's part with the axis plus i times its part against; so from the number with both parts one and from the turned-over number it leaves weight two there at every length. No word of ticks keeps either from the far corner, and the far corner reads them alike
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 20:40 Pacific: "OK, this is my formal permission to proceed with all
 proposed changes", read as calls 61 to 66 as advised, with the cage lead next (the builder's MSG_191, ask 2: whether
 a cage-like word refocuses under the tube form). Perrin, Fuchs and Mosseri, "Tunable Aharonov-Bohm-like cages for
 quantum walks" (arXiv:1910.00845): there a cage is a walk kept in a finite cluster for all time by interference, on
 the diamond chain and the dice lattice. The bridge (row 112; cpart_tick_true and cpart_tick_false).
status: Theorems about the bridge as the builder filed it, through any links. Nothing is derived from the inputs.
statement: in words.
 1. A tick along an axis, from a field held no further along any axis than a corner, leaves a field held no further
    than the corner moved ahead; there its part against the axis is nought, and its part with the axis is the
    corner's two parts relayed, turned by the link.
 2. So, through any links, a word of ticks from such a field with nothing against the axis at the corner leaves at
    the corner moved ahead along every tick the squared length the corner held, on the side with the axis.
 3. So, through any links, every word of ticks leaves at its far corner, from a number held at a place, the squared
    length of the number's part with the axis plus i times its part against.
 4. From the number with both parts one, and from the turned-over number, that is two, at every length.
note: So no word of ticks cages either number in the sense of the literature: each always reaches the far corner of
 the places the word can reach, through any links, the tube form, its reverse and every even link among them. The
 reason is that one path alone reaches that corner, so nothing there can cancel. This says nothing of approximate
 refocusing: the corner's weight is two of the two times two to the ticks each number leaves.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_under_the_tube_form_a_move_by_an_even_step_is_a_turn_at_each_place_so_at_every_place_four_effects_and_their_products_tell_every_state_apart
set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links

namespace APFSib.NoCage
open APFBridge

theorem behind_ahead_self (k : Fin 3) (c : V3) : behind k (ahead k c) = c := by
  fin_cases k <;> simp [ahead, behind]

theorem out_behind (k : Fin 3) (c q : V3) (h : ¬(q.x ≤ (ahead k c).x ∧ q.y ≤ (ahead k c).y ∧ q.z ≤ (ahead k c).z)) :
    ¬((behind k q).x ≤ c.x ∧ (behind k q).y ≤ c.y ∧ (behind k q).z ≤ c.z) := by
  fin_cases k <;> simp [ahead, behind] at h ⊢ <;> omega

theorem out_ahead (k : Fin 3) (c q : V3) (h : ¬(q.x ≤ (ahead k c).x ∧ q.y ≤ (ahead k c).y ∧ q.z ≤ (ahead k c).z)) :
    ¬((ahead k q).x ≤ c.x ∧ (ahead k q).y ≤ c.y ∧ (ahead k q).z ≤ c.z) := by
  fin_cases k <;> simp [ahead] at h ⊢ <;> omega

theorem out_ahead_ahead (k : Fin 3) (c : V3) :
    ¬((ahead k (ahead k c)).x ≤ c.x ∧ (ahead k (ahead k c)).y ≤ c.y ∧ (ahead k (ahead k c)).z ≤ c.z) := by
  fin_cases k <;> simp [ahead] <;> omega

/-- A tick along an axis, from a field held at places no further along any axis than a corner: the field is held at
places no further than the corner moved ahead, its part against the axis there is nought, and its part with the
axis there is the corner's two parts relayed, turned by the link. -/
theorem tick_corner (k : Fin 3) (lnk : V3 → ZMod 4) (ψ : V3 → Num4) (c : V3)
    (hS : ∀ q s, ¬(q.x ≤ c.x ∧ q.y ≤ c.y ∧ q.z ≤ c.z) → cpart s (ψ q) = 0) :
    (∀ q s, ¬(q.x ≤ (ahead k c).x ∧ q.y ≤ (ahead k c).y ∧ q.z ≤ (ahead k c).z) →
      cpart s (tickThrough k lnk ψ q) = 0) ∧
    cpart false (tickThrough k lnk ψ (ahead k c)) = 0 ∧
    cpart true (tickThrough k lnk ψ (ahead k c)) =
      Complex.I ^ (lnk c).val * (cpart true (ψ c) + Complex.I * cpart false (ψ c)) := by
  refine ⟨fun q s hq => ?_, ?_, ?_⟩
  · cases s
    · rw [cpart_tick_false, hS _ true (out_ahead k c q hq), hS _ false (out_ahead k c q hq)]; ring
    · rw [cpart_tick_true, hS _ true (out_behind k c q hq), hS _ false (out_behind k c q hq)]; ring
  · rw [cpart_tick_false, hS _ true (out_ahead_ahead k c), hS _ false (out_ahead_ahead k c)]; ring
  · rw [cpart_tick_true, behind_ahead_self]

/-- Through any links, a word of ticks from a field held no further than a corner, with nothing against the axis
there, leaves at the corner moved ahead along every tick, on the side with the axis, the squared length the corner
held there. -/
theorem run_corner (L : APFOne.Quarter.LinksQ) : ∀ (ks : List (Fin 3)) (ψ : V3 → Num4) (c : V3),
    (∀ q s, ¬(q.x ≤ c.x ∧ q.y ≤ c.y ∧ q.z ≤ c.z) → cpart s (ψ q) = 0) → cpart false (ψ c) = 0 →
      Complex.normSq (cpart true (APFOne.Mirror.runThrough L (ks.map APFOne.Mirror.OneStep.tick) ψ
        (ks.foldl (fun d k => ahead k d) c))) = Complex.normSq (cpart true (ψ c))
  | [], ψ, c, _, _ => rfl
  | k :: ks, ψ, c, hS, hb => by
    obtain ⟨h1, h2, h3⟩ := tick_corner k (L k) ψ c hS
    have ih := run_corner L ks (tickThrough k (L k) ψ) (ahead k c) h1 h2
    simp only [List.map_cons, List.foldl_cons, APFOne.Mirror.runThrough]
    rw [ih, h3, hb, mul_zero, add_zero, map_mul, map_pow, Complex.normSq_I, one_pow, one_mul]

/-- So, through any links, every word of ticks leaves, from a number held at a place, at the place moved ahead along
every one of its ticks, on the side with the axis, the squared length of the number's part with the axis plus i
times its part against. -/
theorem reading_at_the_far_corner (L : APFOne.Quarter.LinksQ) (k0 : Fin 3) (ks : List (Fin 3)) (p : V3)
    (v : Num4) :
    (reading L ((k0 :: ks).map APFOne.Mirror.OneStep.tick) p ((k0 :: ks).foldl (fun d k => ahead k d) p) true v : ℝ) =
      Complex.normSq (cpart true v + Complex.I * cpart false v) := by
  have hS : ∀ q s, ¬(q.x ≤ p.x ∧ q.y ≤ p.y ∧ q.z ≤ p.z) → cpart s (onlyAt p v q) = 0 := by
    intro q s hq
    have hne : q ≠ p := by intro h; subst h; exact hq ⟨le_refl _, le_refl _, le_refl _⟩
    cases s <;> simp [onlyAt, hne, cpart, APFSib.Tomography.c_zero]
  obtain ⟨h1, h2, h3⟩ := tick_corner k0 (L k0) (onlyAt p v) p hS
  unfold reading
  rw [weight_partOn]
  simp only [List.map_cons, List.foldl_cons, APFOne.Mirror.runThrough]
  have e := run_corner L ks (tickThrough k0 (L k0) (onlyAt p v)) (ahead k0 p) h1 h2
  rw [e, h3, map_mul, map_pow, Complex.normSq_I, one_pow, one_mul]
  simp [onlyAt]

/-- Through any links, every word of ticks leaves weight two at its far corner on the side with the axis from the
number with both parts one: no word of ticks keeps it from the far corner of the places the word can reach. -/
theorem every_word_of_ticks_leaves_weight_two_at_its_far_corner_from_both_ones (L : APFOne.Quarter.LinksQ)
    (k0 : Fin 3) (ks : List (Fin 3)) (p : V3) :
    reading L ((k0 :: ks).map APFOne.Mirror.OneStep.tick) p ((k0 :: ks).foldl (fun d k => ahead k d) p) true
      ⟨1, 0, 1, 0⟩ = 2 := by
  have h := reading_at_the_far_corner L k0 ks p ⟨1, 0, 1, 0⟩
  simp [cpart, Complex.normSq_apply, APFSib.Tomography.c_one] at h
  norm_num at h
  exact_mod_cast h

/-- And from the turned-over number, weight two as well: the far corner reads the two numbers alike. -/
theorem every_word_of_ticks_leaves_weight_two_at_its_far_corner_from_the_turned_over (L : APFOne.Quarter.LinksQ)
    (k0 : Fin 3) (ks : List (Fin 3)) (p : V3) :
    reading L ((k0 :: ks).map APFOne.Mirror.OneStep.tick) p ((k0 :: ks).foldl (fun d k => ahead k d) p) true
      ⟨1, 0, -1, 0⟩ = 2 := by
  have h := reading_at_the_far_corner L k0 ks p ⟨1, 0, -1, 0⟩
  simp [cpart, Complex.normSq_apply, APFSib.Tomography.c_one] at h
  norm_num at h
  exact_mod_cast h

end APFSib.NoCage
