/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, carried in tree form from Sib's file, 2026-12-08; not gated, not reviewed)
name: APFSib_through_any_links_a_tick_spreads_one_step_at_most_and_what_reaches_the_far_place_is_never_nought_so_no_list_of_ticks_keeps_a_number_at_its_place
title: Sib's 252, in tree form: through any links a tick spreads by one step at most; at the far place only the part with the axis arrives; what reaches the far place is never nought; so no list of ticks keeps a number at its place
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Sib's AraiCheck/EveryTickWordSpreads.lean (sha256 ad14bdf62622b7af…), with her MSG 252,
 built here beside the tree first (ten theorems, standard axioms). Her theorems and proofs are carried word for
 word, with one change: where she split an axis by the grid's every_axis, this file splits it by fin_cases, so that
 it imports nothing beyond the ends and row 492's world. Her definitions are in the definition file of this row.
status: PROVED as stated, about the SUPPLIED tick through links. Nothing is derived from the inputs.
statement: in words. 1. For any links, if nothing lies beyond a level of the sum of coordinates, after a tick nothing
 lies beyond the next level. 2. If nothing lies beyond a place, one step ahead of it a tick leaves the part with the
 axis of the relay of what was there, turned by the link, and nought against. 3. For any links and any list of
 ticks, from a field with nothing beyond a place and there a number with a part with the axis not nought and nought
 against, the far place after the run holds a number of the same kind. 4. So, for any links, a nonempty list of
 ticks and a number whose relay has a part with the axis not nought, the far place is not the place, and the run of
 the number held alone at the place leaves something at the far place: no list of ticks keeps a number at its place.
note: Sib's reading of it, in her 252: it shuts "turn in place" as a way to lift the bridge's restriction. That
 reading is hers. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or
 that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheSumOfAPlacesCoordinatesARunOfTicksAlongListedAxesThroughLinksAndTheFarPlaceOneStepAheadAlongEachListedAxis
import Theorems.Thm_APFSib_the_grids_tick_read_through_quarter_turn_links_carries_a_quarter_turn_made_place_by_place_and_no_tick_through_links_carries_a_side_exchange
import Mathlib.Tactic.FinCases

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links

namespace APFSib.EveryTickWordSpreads

theorem sm_ahead (k : Fin 3) (p : V3) : sm (ahead k p) = sm p + 1 := by
  fin_cases k <;> simp only [sm, ahead] <;> ring

theorem sm_behind (k : Fin 3) (p : V3) : sm (behind k p) = sm p - 1 := by
  fin_cases k <;> simp only [sm, behind] <;> ring

theorem behind_ahead (k : Fin 3) (p : V3) : behind k (ahead k p) = p := by
  fin_cases k <;> simp only [behind, ahead] <;> ext <;> simp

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
