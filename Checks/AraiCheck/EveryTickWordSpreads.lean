import Theorems.Thm_APFSib_the_grids_tick_read_through_quarter_turn_links_carries_a_quarter_turn_made_place_by_place_and_no_tick_through_links_carries_a_side_exchange
import Theorems.Thm_APFPaper6_marks_on_the_grid_a_way_between_places_meets_marks

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links

namespace APFSib.EveryTickWordSpreads

/-- The sum of a place's coordinates. -/
def sm (p : V3) : ℤ := p.x + p.y + p.z

theorem sm_ahead (k : Fin 3) (p : V3) : sm (ahead k p) = sm p + 1 := by
  rcases APFPaper6.MarkGrid.every_axis k with rfl | rfl | rfl <;> simp only [sm, ahead] <;> ring

theorem sm_behind (k : Fin 3) (p : V3) : sm (behind k p) = sm p - 1 := by
  rcases APFPaper6.MarkGrid.every_axis k with rfl | rfl | rfl <;> simp only [sm, behind] <;> ring

theorem behind_ahead (k : Fin 3) (p : V3) : behind k (ahead k p) = p := by
  rcases APFPaper6.MarkGrid.every_axis k with rfl | rfl | rfl <;> simp only [behind, ahead] <;> ext <;> simp

/-- A run of ticks along the listed axes, through links `L`, first tick first. -/
def runTicks (L : Fin 3 → V3 → ZMod 4) : List (Fin 3) → (V3 → Num4) → (V3 → Num4)
  | [], ψ => ψ
  | k :: l, ψ => runTicks L l (tickThrough k (L k) ψ)

/-- The far place: one step ahead along each listed axis. -/
def far : List (Fin 3) → V3 → V3
  | [], p => p
  | k :: l, p => far l (ahead k p)

theorem relay_zero : APFPaper6.MarkWorld.relay ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp [APFPaper6.MarkWorld.relay]

/-- A quarter turn to any power leaves the part with the axis nought exactly where it was nought. -/
theorem iPow_with_part_zero (n : ZMod 4) : ∀ q : Num4,
    ((iPow n q).r = 0 ∧ (iPow n q).x = 0) ↔ (q.r = 0 ∧ q.x = 0) := by
  unfold iPow
  induction n.val with
  | zero => intro q; simp
  | succ m ih =>
    intro q
    rw [Function.iterate_succ_apply, ih, iTurn_apply]
    simp only [neg_eq_zero]
    exact and_comm

/-- 1. **A tick spreads by one step at most.** -/
theorem a_tick_spreads_one_step (k : Fin 3) (lnk : V3 → ZMod 4) (ψ : V3 → Num4) (n : ℤ)
    (h : ∀ q, sm q > n → ψ q = ⟨0, 0, 0, 0⟩) : ∀ q, sm q > n + 1 → tickThrough k lnk ψ q = ⟨0, 0, 0, 0⟩ := by
  intro q hq
  have hb := h (behind k q) (by rw [sm_behind]; omega)
  have ha := h (ahead k q) (by rw [sm_ahead]; omega)
  simp only [tickThrough, hb, ha, relay_zero, iPow_zero_num, trueFrom]

/-- 2. **At the far place, only the part with the axis arrives.** If nothing lies beyond `p`, then one step ahead of
`p` the tick leaves the part with the axis of the relay of what was at `p`, turned by the link, and nought against. -/
theorem at_the_far_place (k : Fin 3) (lnk : V3 → ZMod 4) (ψ : V3 → Num4) (p : V3)
    (h : ∀ q, sm q > sm p → ψ q = ⟨0, 0, 0, 0⟩) :
    tickThrough k lnk ψ (ahead k p) =
      ⟨(iPow (lnk p) (APFPaper6.MarkWorld.relay (ψ p))).r, (iPow (lnk p) (APFPaper6.MarkWorld.relay (ψ p))).x, 0, 0⟩ := by
  have ha := h (ahead k (ahead k p)) (by rw [sm_ahead, sm_ahead]; omega)
  simp only [tickThrough, behind_ahead, ha, relay_zero, iPow_zero_num, trueFrom]

theorem relay_with_only (a b : ℤ) : APFPaper6.MarkWorld.relay ⟨a, b, 0, 0⟩ = ⟨a, b, a, b⟩ := by
  simp [APFPaper6.MarkWorld.relay]

/-- 3. **What reaches the far place is never nought.** For any links and any list of ticks, start from a field with
nothing beyond `p` and at `p` a number whose part with the axis is not nought, with nought against. After the run,
the far place holds a number of the same kind: not nought with the axis, nought against. -/
theorem the_far_place_keeps_something (L : Fin 3 → V3 → ZMod 4) :
    ∀ (l : List (Fin 3)) (ψ : V3 → Num4) (p : V3), (∀ q, sm q > sm p → ψ q = ⟨0, 0, 0, 0⟩) →
      (ψ p).y = 0 → (ψ p).z = 0 → ((ψ p).r ≠ 0 ∨ (ψ p).x ≠ 0) →
      (runTicks L l ψ (far l p)).y = 0 ∧ (runTicks L l ψ (far l p)).z = 0 ∧
        ((runTicks L l ψ (far l p)).r ≠ 0 ∨ (runTicks L l ψ (far l p)).x ≠ 0) := by
  intro l
  induction l with
  | nil => intro ψ p _ hy hz hne; exact ⟨hy, hz, hne⟩
  | cons k l ih =>
    intro ψ p hsup hy hz hne
    simp only [runTicks, far]
    apply ih
    · intro q hq
      exact a_tick_spreads_one_step k (L k) ψ (sm p) hsup q (by rw [sm_ahead] at hq; omega)
    · rw [at_the_far_place k (L k) ψ p hsup]
    · rw [at_the_far_place k (L k) ψ p hsup]
    · rw [at_the_far_place k (L k) ψ p hsup]
      generalize ψ p = w at hy hz hne ⊢
      obtain ⟨r, x, y, z⟩ := w
      simp only at hy hz hne
      subst hy hz
      rw [relay_with_only]
      by_contra hc
      have hc' : (iPow (L k p) ⟨r, x, r, x⟩).r = 0 ∧ (iPow (L k p) ⟨r, x, r, x⟩).x = 0 := by
        constructor
        · by_contra h1; exact hc (Or.inl h1)
        · by_contra h1; exact hc (Or.inr h1)
      rw [iPow_with_part_zero] at hc'
      rcases hne with h | h
      · exact h hc'.1
      · exact h hc'.2

/-- 4. **No list of ticks keeps a number at its place.** For any links, any nonempty list of ticks and any number
whose relay has a part with the axis not nought, the run of the number held alone at `p` leaves something at the far
place, which is not `p`. -/
theorem no_list_of_ticks_keeps_a_number_at_its_place (L : Fin 3 → V3 → ZMod 4) (k : Fin 3) (l : List (Fin 3))
    (p : V3) (v : Num4)
    (hv : (iPow (L k p) (APFPaper6.MarkWorld.relay v)).r ≠ 0 ∨ (iPow (L k p) (APFPaper6.MarkWorld.relay v)).x ≠ 0) :
    far (k :: l) p ≠ p ∧ runTicks L (k :: l) (onlyAt p v) (far (k :: l) p) ≠ ⟨0, 0, 0, 0⟩ := by
  have hsup : ∀ q, sm q > sm p → onlyAt p v q = ⟨0, 0, 0, 0⟩ := by
    intro q hq; simp only [onlyAt]; split_ifs with h
    · subst h; omega
    · rfl
  have hfar : ∀ (l : List (Fin 3)) (q : V3), sm (far l q) = sm q + l.length := by
    intro l; induction l with
    | nil => intro q; simp [far]
    | cons k l ih => intro q; simp only [far, ih, sm_ahead, List.length_cons]; push_cast; ring
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := hfar (k :: l) p; rw [h] at this; simp at this; omega
  · have key := the_far_place_keeps_something L l (tickThrough k (L k) (onlyAt p v)) (ahead k p)
      (fun q hq => a_tick_spreads_one_step k (L k) _ (sm p) hsup q (by rw [sm_ahead] at hq; omega))
      (by rw [at_the_far_place k (L k) _ p hsup])
      (by rw [at_the_far_place k (L k) _ p hsup])
      (by rw [at_the_far_place k (L k) _ p hsup]; simp only [onlyAt, if_true]; exact hv)
    simp only [runTicks, far] at h
    rw [h] at key
    simp at key

end APFSib.EveryTickWordSpreads
