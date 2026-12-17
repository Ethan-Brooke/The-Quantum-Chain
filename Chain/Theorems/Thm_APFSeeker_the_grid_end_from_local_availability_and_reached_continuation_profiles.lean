/-
APF Foundation Ledger — private research, Seeker 220
name: APFSeeker_the_grid_end_from_local_availability_and_reached_continuation_profiles
title: The grid embedding needs only one-hop availability and identification by reached profiles
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, original two modulators, rows 1572 and 2279.
statement: The grid embedding needs only one-hop availability and identification by reached profiles. The scope is the indicated typed action and observation family.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFOne_the_grids_end_with_an_edge_the_places_runs_that_can_be_made_reach_sit_one_to_one_in_the_grid_a_horizon_by_length_gives_a_bounded_piece_and_a_ring_wider_than_twice_it_meets_it

set_option autoImplicit false

namespace Seeker.Grid220

open APFOriented APFOriented.Test APFOne.GridWithAnEdge

/-- A suffix is written newest hop first. Both definedness and answers on
the common domain matter. No separation by the immediate record list is used. -/
theorem localIff {P ι : Type*} {d : ℕ} (reach : List (Fin d × Bool) → P)
    (cnt : List (Fin d × Bool) → Fin d → ℤ)
    (h0 : cnt [] = 0)
    (hs : ∀ (h : Fin d × Bool) (w : List (Fin d × Bool)),
      cnt (h :: w) = (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + cnt w)
    (Made : List (Fin d × Bool) → Prop) (hMt : ∀ h w, Made (h :: w) → Made w)
    (ρ : ι → P → Bool)
    (hOM : ∀ k, ∀ w w', Made w → Made w' → omult hopBack (runDrawing w) = omult hopBack (runDrawing w') →
      ρ k (reach w) = ρ k (reach w')) :
    (∀ h w w', Made w → Made w' → cnt w = cnt w' →
      (Made (h :: w) ↔ Made (h :: w'))) ↔
    ∀ w w', Made w → Made w' → cnt w = cnt w' →
      (∀ u, Made (u ++ w) ↔ Made (u ++ w')) ∧
      ∀ u, Made (u ++ w) → Made (u ++ w') → ∀ k,
        ρ k (reach (u ++ w)) = ρ k (reach (u ++ w')) := by
  constructor
  · intro step w w' hw hw' e
    have eq (u : List (Fin d × Bool)) : cnt (u ++ w) = cnt (u ++ w') := by
      induction u with
      | nil => exact e
      | cons h v ih => rw [List.cons_append, List.cons_append, hs, hs, ih]
    constructor
    · intro u
      induction u with
      | nil => exact iff_of_true hw hw'
      | cons h v ih =>
        rw [List.cons_append, List.cons_append]
        constructor
        · intro m
          have s := hMt h _ m
          exact (step h _ _ s (ih.mp s) (eq v)).mp m
        · intro m
          have s := hMt h _ m
          exact (step h _ _ (ih.mpr s) s (eq v)).mpr m
    · exact fun u m m' k => hOM k _ _ m m'
        (equal_counts_give_equal_oriented_multiplicities cnt h0 hs _ _ (eq u))
  · exact fun profiles h w w' hw hw' e => (profiles w w' hw hw' e).1 [h]

/-- Row 1572's reached-place conclusion. Its construction of e is retained.
Only the injection argument changes. Identification uses the declared future
tests on reached cuts. An unrepresented physical test would need its own check. -/
theorem gridEnd {P ι : Type*} {d : ℕ}
    (hop : Fin d × Bool → P → P) (o : P) (reach : List (Fin d × Bool) → P)
    (cnt : List (Fin d × Bool) → Fin d → ℤ) (hr0 : reach [] = o)
    (hrs : ∀ (h : Fin d × Bool) (w : List (Fin d × Bool)), reach (h :: w) = hop h (reach w))
    (h0 : cnt [] = 0)
    (hs : ∀ (h : Fin d × Bool) (w : List (Fin d × Bool)),
      cnt (h :: w) = (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + cnt w)
    (Made : List (Fin d × Bool) → Prop) (hM0 : Made []) (hMt : ∀ h w, Made (h :: w) → Made w)
    (ρ : ι → P → Bool)
    (localHop : ∀ h w w', Made w → Made w' → cnt w = cnt w' →
      (Made (h :: w) ↔ Made (h :: w')))
    (identify : ∀ w w', Made w → Made w' →
      (∀ u, Made (u ++ w) ↔ Made (u ++ w')) →
      (∀ u, Made (u ++ w) → Made (u ++ w') → ∀ k,
        ρ k (reach (u ++ w)) = ρ k (reach (u ++ w'))) → reach w = reach w')
    (hOM : ∀ k, ∀ w w', Made w → Made w' → omult hopBack (runDrawing w) = omult hopBack (runDrawing w') →
      ρ k (reach w) = ρ k (reach w'))
    (hedge : ∀ w w', Made w → Made w' → reach w = reach w' → cnt w = cnt w') :
    ∃ e : {p : P // ∃ w, Made w ∧ reach w = p} → (Fin d → ℤ), Function.Injective e ∧
      e ⟨o, [], hM0, hr0⟩ = 0 ∧
      (∀ w (hw : Made w), e ⟨reach w, w, hw, rfl⟩ = cnt w) ∧
      (∀ (h : Fin d × Bool) w (hw : Made (h :: w)),
        e ⟨hop h (reach w), h :: w, hw, hrs h w⟩ =
          (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + e ⟨reach w, w, hMt h w hw, rfl⟩) ∧
      ∀ v, (∃ p, e p = v) ↔ ∃ w, Made w ∧ cnt w = v := by
  classical
  let e : {p : P // ∃ w, Made w ∧ reach w = p} → (Fin d → ℤ) := fun p => cnt p.2.choose
  have he : ∀ w (hw : Made w) (p : {p : P // ∃ w, Made w ∧ reach w = p}), p.1 = reach w → e p = cnt w := by
    intro w hw p hp
    have hs' := p.2.choose_spec
    exact hedge _ _ hs'.1 hw (hs'.2.trans hp)
  refine ⟨e, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q hpq
    have hp := p.2.choose_spec
    have hq := q.2.choose_spec
    apply Subtype.ext
    rw [← hp.2, ← hq.2]
    have e := (localIff reach cnt h0 hs Made hMt ρ hOM).mp localHop _ _ hp.1 hq.1 hpq
    exact identify _ _ hp.1 hq.1 e.1 e.2
  · rw [he [] hM0 _ hr0.symm, h0]
  · intro w hw
    exact he w hw _ rfl
  · intro h w hw
    rw [he (h :: w) hw _ (hrs h w).symm, he w (hMt h w hw) _ rfl, hs]
  · intro v
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p.2.choose, p.2.choose_spec.1, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨reach w, w, hw, rfl⟩, he w hw _ rfl⟩

/-- Even the master's own horizon of two steps permits a stale count.
Its coordinate records agree and a common next offer distinguishes the histories. -/
theorem boundedControl :
    ∃ w w' : List (Fin 1 × Bool), Bounded 2 w ∧ Bounded 2 w' ∧
      runCount w = runCount w' ∧
      (∀ k, coordRecord k (runCount w) = coordRecord k (runCount w')) ∧
      Bounded 2 ((0,true) :: w) ∧ ¬ Bounded 2 ((0,true) :: w') := by
  have e : runCount ([] : List (Fin 1 × Bool)) = runCount [(0,false),(0,true)] := by
    simp [runCount]
  exact ⟨[], [(0,false),(0,true)], by unfold Bounded; decide, by unfold Bounded; decide, e, fun k => congrArg (coordRecord k) e,
    by unfold Bounded; decide, by unfold Bounded; decide⟩

end Seeker.Grid220
