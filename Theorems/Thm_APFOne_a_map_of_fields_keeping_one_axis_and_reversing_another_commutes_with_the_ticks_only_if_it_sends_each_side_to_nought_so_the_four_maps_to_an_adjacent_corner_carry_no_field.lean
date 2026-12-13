/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-13, pass 671; research, record 196)
name: APFOne_a_map_of_fields_keeping_one_axis_and_reversing_another_commutes_with_the_ticks_only_if_it_sends_each_side_to_nought_so_the_four_maps_to_an_adjacent_corner_carry_no_field
title: A map of fields, made of a map of places and a map at each place, that keeps one axis and reverses another
 commutes with the ticks along both only if it sends every number held on one side to nought; so none of the four maps
 of a counted square that take a corner to an adjacent corner carries a field, through any links
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-13 14:00 Pacific: "Let's proceed", after ledger 404's open item for this
 seat, B5's adjacent corners. NOTE pass 649 (by script, maps with the parts kept or exchanged and a phase a place) and
 pass 671's scan (by script, every signed permutation of the axes with every translation, and the most general
 complex-linear map at each place): the tube form's adjacent corners are reached by none. This types the half of that
 which holds through any links. Built on Sib's tick through links.
status: PROVED (standard axioms).
statement: in words. Let σ be a one-to-one map of places and f a map at each place that keeps nought, and T the map of
 fields that reads ψ at σ p and applies f p. Suppose σ takes the line along axis k' through every place to the line
 along axis k through its image, keeping direction, and the line along axis j' to the line along axis j, reversing
 direction.
 1. If T carries the tick along k to the tick along k', and the tick along j to the tick along j', through links L,
    then at every place f sends every number held on the side with the axis alone, and every number held on the side
    against it alone, to nought. Whatever L is.
 2. So if each f p is additive, T carries every field to nought.
 3. The four maps of the counted square at the origin that take a corner to an adjacent corner each keep one axis and
    reverse the other, so each carries no field in that way: the quarter turn (1 - y, x, z), pairing the ticks along
    the first and second axes; the other quarter turn (y, 1 - x, z); the mirror (1 - x, y, z), each tick to its own; and
    the mirror (x, 1 - y, z), each tick to its own.
note: The other half is by script, not typed: the maps that keep every axis or reverse every axis. Under the tube
 form, the only ones carrying a field take the origin's class to itself or to the diagonal corner (pass 650); their map
 at each place is forced to one number (keeping) or one number times the exchange (reversing), and the loop counts then
 fix the class. With pass 650, the two adjacent classes are the ones no symmetry of the world reaches. Research row: not
 an installed count change (record 196). No lane. No claim that the transfer is forced, that the carrier gap is closed
 or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_AFieldCarriedByAMapOfPlacesWithAMapAtEachPlaceAndTheFourMapsOfACountedSquareThatTakeACornerToAnAdjacentCorner
import Theorems.Thm_APFSib_the_grids_tick_read_through_quarter_turn_links_carries_a_quarter_turn_made_place_by_place_and_no_tick_through_links_carries_a_side_exchange

set_option autoImplicit false

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.MarkWorld APFSib.Links APFOne.SibsCarryingByComplexMultiples

namespace APFOne.AdjacentCorners

/-! ### 1. The relay on a number held on one side -/

theorem relay_nought : relay ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp [relay]

theorem iPow_relay_iPow_neg (c : ZMod 4) (u : Num4) : iPow c (relay (iPow (-c) u)) = relay u := by
  rw [relay_iPow, ← iPow_add, add_neg_cancel, APFSib.Links.iPow_zero]

theorem iPow_neg_relay_iPow (c : ZMod 4) (u : Num4) : iPow (-c) (relay (iPow c u)) = relay u := by
  rw [relay_iPow, ← iPow_add, neg_add_cancel, APFSib.Links.iPow_zero]

theorem relay_with (s t : ℤ) : trueFrom (relay ⟨s, t, 0, 0⟩) ⟨0, 0, 0, 0⟩ = ⟨s, t, 0, 0⟩ := by
  simp [relay, trueFrom]

theorem relay_against (s t : ℤ) : trueFrom ⟨0, 0, 0, 0⟩ (relay ⟨s, t, 0, 0⟩) = ⟨0, 0, s, t⟩ := by
  simp [relay, trueFrom]

/-! ### 2. Keeping one axis and reversing another -/

/-- 1. Such a map sends every number held on one side alone to nought, through any links. -/
theorem keeping_one_axis_and_reversing_another_sends_each_side_to_nought (L : Fin 3 → V3 → ZMod 4)
    (σ : V3 → V3) (hσ : Function.Injective σ) (f : V3 → Num4 → Num4)
    (hf0 : ∀ q, f q ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩) (k k' j j' : Fin 3)
    (hk : ∀ p, σ (behind k' p) = behind k (σ p) ∧ σ (ahead k' p) = ahead k (σ p))
    (hj : ∀ p, σ (behind j' p) = ahead j (σ p) ∧ σ (ahead j' p) = behind j (σ p))
    (hck : ∀ ψ, mapF σ f (tickThrough k (L k) ψ) = tickThrough k' (L k') (mapF σ f ψ))
    (hcj : ∀ ψ, mapF σ f (tickThrough j (L j) ψ) = tickThrough j' (L j') (mapF σ f ψ)) (p : V3) (s t : ℤ) :
    f p ⟨s, t, 0, 0⟩ = ⟨0, 0, 0, 0⟩ ∧ f p ⟨0, 0, s, t⟩ = ⟨0, 0, 0, 0⟩ := by
  have hne : ∀ m : Fin 3, σ (ahead m p) ≠ σ (behind m p) := fun m h => behind_ne_ahead m p (hσ h).symm
  have hne' : ∀ m : Fin 3, σ (behind m p) ≠ σ (ahead m p) := fun m h => behind_ne_ahead m p (hσ h)
  -- the side with the axis, along the kept axis
  have e1 := congrFun (hck (onlyAt (σ (behind k' p)) (iPow (-(L k (behind k (σ p)))) ⟨s, t, 0, 0⟩))) p
  simp only [mapF, tickThrough, onlyAt, ← (hk p).1, ← (hk p).2, if_neg (hne k'), ↓reduceIte] at e1
  simp only [hf0, relay_nought, iPow_zero_num] at e1
  rw [iPow_relay_iPow_neg, relay_with] at e1
  -- the side with the axis, along the reversed axis
  have e2 := congrFun (hcj (onlyAt (σ (ahead j' p)) (iPow (-(L j (behind j (σ p)))) ⟨s, t, 0, 0⟩))) p
  simp only [mapF, tickThrough, onlyAt, ← (hj p).1, ← (hj p).2, if_neg (hne' j'), ↓reduceIte] at e2
  simp only [hf0, relay_nought, iPow_zero_num] at e2
  rw [iPow_relay_iPow_neg, relay_with] at e2
  -- the side against the axis, along the kept axis
  have e3 := congrFun (hck (onlyAt (σ (ahead k' p)) (iPow (L k (σ p)) ⟨s, t, 0, 0⟩))) p
  simp only [mapF, tickThrough, onlyAt, ← (hk p).1, ← (hk p).2, if_neg (hne' k'), ↓reduceIte] at e3
  simp only [hf0, relay_nought, iPow_zero_num] at e3
  rw [iPow_neg_relay_iPow, relay_against] at e3
  -- the side against the axis, along the reversed axis
  have e4 := congrFun (hcj (onlyAt (σ (behind j' p)) (iPow (L j (σ p)) ⟨s, t, 0, 0⟩))) p
  simp only [mapF, tickThrough, onlyAt, ← (hj p).1, ← (hj p).2, if_neg (hne j'), ↓reduceIte] at e4
  simp only [hf0, relay_nought, iPow_zero_num] at e4
  rw [iPow_neg_relay_iPow, relay_against] at e4
  constructor
  · have hr := congrArg Num4.r e2
    have hx := congrArg Num4.x e2
    have hy := congrArg Num4.y e1
    have hz := congrArg Num4.z e1
    simp only [trueFrom] at hr hx hy hz
    exact Num4.ext hr hx hy hz
  · have hr := congrArg Num4.r e3
    have hx := congrArg Num4.x e3
    have hy := congrArg Num4.y e4
    have hz := congrArg Num4.z e4
    simp only [trueFrom] at hr hx hy hz
    exact Num4.ext hr hx hy hz

/-- 2. So if each map at a place is additive, the map carries every field to nought. -/
theorem keeping_one_axis_and_reversing_another_carries_no_field (L : Fin 3 → V3 → ZMod 4)
    (σ : V3 → V3) (hσ : Function.Injective σ) (f : V3 → Num4 → Num4)
    (hadd : ∀ q u v, f q (add4 u v) = add4 (f q u) (f q v)) (k k' j j' : Fin 3)
    (hk : ∀ p, σ (behind k' p) = behind k (σ p) ∧ σ (ahead k' p) = ahead k (σ p))
    (hj : ∀ p, σ (behind j' p) = ahead j (σ p) ∧ σ (ahead j' p) = behind j (σ p))
    (hck : ∀ ψ, mapF σ f (tickThrough k (L k) ψ) = tickThrough k' (L k') (mapF σ f ψ))
    (hcj : ∀ ψ, mapF σ f (tickThrough j (L j) ψ) = tickThrough j' (L j') (mapF σ f ψ)) (q : V3) (v : Num4) :
    f q v = ⟨0, 0, 0, 0⟩ := by
  have hf0 : ∀ q, f q ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by
    intro q
    have h := hadd q ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
    have e : add4 (⟨0, 0, 0, 0⟩ : Num4) ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by simp [add4]
    rw [e] at h
    have hr := congrArg Num4.r h
    have hx := congrArg Num4.x h
    have hy := congrArg Num4.y h
    have hz := congrArg Num4.z h
    simp only [add4] at hr hx hy hz
    exact Num4.ext (by show (f q _).r = 0; omega) (by show (f q _).x = 0; omega)
      (by show (f q _).y = 0; omega) (by show (f q _).z = 0; omega)
  have hv : v = add4 ⟨v.r, v.x, 0, 0⟩ ⟨0, 0, v.y, v.z⟩ := by
    cases v
    simp [add4]
  obtain ⟨h1, -⟩ := keeping_one_axis_and_reversing_another_sends_each_side_to_nought L σ hσ f hf0 k k' j j' hk hj
    hck hcj q v.r v.x
  obtain ⟨-, h2⟩ := keeping_one_axis_and_reversing_another_sends_each_side_to_nought L σ hσ f hf0 k k' j j' hk hj
    hck hcj q v.y v.z
  rw [hv, hadd, h1, h2]
  simp [add4]

/-! ### 3. The four maps of a counted square that take a corner to an adjacent corner -/

theorem turnQ_origin : turnQ ⟨0, 0, 0⟩ = ⟨1, 0, 0⟩ := by simp [turnQ]
theorem turnQ'_origin : turnQ' ⟨0, 0, 0⟩ = ⟨0, 1, 0⟩ := by simp [turnQ']
theorem mirX_origin : mirX ⟨0, 0, 0⟩ = ⟨1, 0, 0⟩ := by simp [mirX]
theorem mirY_origin : mirY ⟨0, 0, 0⟩ = ⟨0, 1, 0⟩ := by simp [mirY]

theorem turnQ_injective : Function.Injective turnQ := by
  intro p q h
  have hx := congrArg V3.x h
  have hy := congrArg V3.y h
  have hz := congrArg V3.z h
  simp only [turnQ] at hx hy hz
  exact V3.ext hy (by omega) hz

theorem turnQ'_injective : Function.Injective turnQ' := by
  intro p q h
  have hx := congrArg V3.x h
  have hy := congrArg V3.y h
  have hz := congrArg V3.z h
  simp only [turnQ'] at hx hy hz
  exact V3.ext (by omega) hx hz

theorem mirX_injective : Function.Injective mirX := by
  intro p q h
  have hx := congrArg V3.x h
  have hy := congrArg V3.y h
  have hz := congrArg V3.z h
  simp only [mirX] at hx hy hz
  exact V3.ext (by omega) hy hz

theorem mirY_injective : Function.Injective mirY := by
  intro p q h
  have hx := congrArg V3.x h
  have hy := congrArg V3.y h
  have hz := congrArg V3.z h
  simp only [mirY] at hx hy hz
  exact V3.ext hx (by omega) hz

theorem turnQ_kept (p : V3) : turnQ (behind 0 p) = behind 1 (turnQ p) ∧ turnQ (ahead 0 p) = ahead 1 (turnQ p) :=
  ⟨rfl, rfl⟩

theorem turnQ_reversed (p : V3) :
    turnQ (behind 1 p) = ahead 0 (turnQ p) ∧ turnQ (ahead 1 p) = behind 0 (turnQ p) := by
  constructor
  · show (⟨1 - (p.y - 1), p.x, p.z⟩ : V3) = ⟨1 - p.y + 1, p.x, p.z⟩
    congr 1
    ring
  · show (⟨1 - (p.y + 1), p.x, p.z⟩ : V3) = ⟨1 - p.y - 1, p.x, p.z⟩
    congr 1
    ring

theorem turnQ'_kept (p : V3) :
    turnQ' (behind 1 p) = behind 0 (turnQ' p) ∧ turnQ' (ahead 1 p) = ahead 0 (turnQ' p) :=
  ⟨rfl, rfl⟩

theorem turnQ'_reversed (p : V3) :
    turnQ' (behind 0 p) = ahead 1 (turnQ' p) ∧ turnQ' (ahead 0 p) = behind 1 (turnQ' p) := by
  constructor
  · show (⟨p.y, 1 - (p.x - 1), p.z⟩ : V3) = ⟨p.y, 1 - p.x + 1, p.z⟩
    congr 1
    ring
  · show (⟨p.y, 1 - (p.x + 1), p.z⟩ : V3) = ⟨p.y, 1 - p.x - 1, p.z⟩
    congr 1
    ring

theorem mirX_kept (p : V3) : mirX (behind 1 p) = behind 1 (mirX p) ∧ mirX (ahead 1 p) = ahead 1 (mirX p) :=
  ⟨rfl, rfl⟩

theorem mirX_reversed (p : V3) : mirX (behind 0 p) = ahead 0 (mirX p) ∧ mirX (ahead 0 p) = behind 0 (mirX p) := by
  constructor
  · show (⟨1 - (p.x - 1), p.y, p.z⟩ : V3) = ⟨1 - p.x + 1, p.y, p.z⟩
    congr 1
    ring
  · show (⟨1 - (p.x + 1), p.y, p.z⟩ : V3) = ⟨1 - p.x - 1, p.y, p.z⟩
    congr 1
    ring

theorem mirY_kept (p : V3) : mirY (behind 0 p) = behind 0 (mirY p) ∧ mirY (ahead 0 p) = ahead 0 (mirY p) :=
  ⟨rfl, rfl⟩

theorem mirY_reversed (p : V3) : mirY (behind 1 p) = ahead 1 (mirY p) ∧ mirY (ahead 1 p) = behind 1 (mirY p) := by
  constructor
  · show (⟨p.x, 1 - (p.y - 1), p.z⟩ : V3) = ⟨p.x, 1 - p.y + 1, p.z⟩
    congr 1
    ring
  · show (⟨p.x, 1 - (p.y + 1), p.z⟩ : V3) = ⟨p.x, 1 - p.y - 1, p.z⟩
    congr 1
    ring

/-- 3. The quarter turn (1 - y, x, z), pairing the ticks along the first two axes, carries no field. -/
theorem the_quarter_turn_to_the_corner_east_carries_no_field (L : Fin 3 → V3 → ZMod 4) (f : V3 → Num4 → Num4)
    (hadd : ∀ q u v, f q (add4 u v) = add4 (f q u) (f q v))
    (h1 : ∀ ψ, mapF turnQ f (tickThrough 1 (L 1) ψ) = tickThrough 0 (L 0) (mapF turnQ f ψ))
    (h0 : ∀ ψ, mapF turnQ f (tickThrough 0 (L 0) ψ) = tickThrough 1 (L 1) (mapF turnQ f ψ)) (q : V3) (v : Num4) :
    f q v = ⟨0, 0, 0, 0⟩ :=
  keeping_one_axis_and_reversing_another_carries_no_field L turnQ turnQ_injective f hadd 1 0 0 1 turnQ_kept
    turnQ_reversed h1 h0 q v

/-- 3. The other quarter turn (y, 1 - x, z) carries no field. -/
theorem the_quarter_turn_to_the_corner_north_carries_no_field (L : Fin 3 → V3 → ZMod 4) (f : V3 → Num4 → Num4)
    (hadd : ∀ q u v, f q (add4 u v) = add4 (f q u) (f q v))
    (h0 : ∀ ψ, mapF turnQ' f (tickThrough 0 (L 0) ψ) = tickThrough 1 (L 1) (mapF turnQ' f ψ))
    (h1 : ∀ ψ, mapF turnQ' f (tickThrough 1 (L 1) ψ) = tickThrough 0 (L 0) (mapF turnQ' f ψ)) (q : V3) (v : Num4) :
    f q v = ⟨0, 0, 0, 0⟩ :=
  keeping_one_axis_and_reversing_another_carries_no_field L turnQ' turnQ'_injective f hadd 0 1 1 0 turnQ'_kept
    turnQ'_reversed h0 h1 q v

/-- 3. The mirror (1 - x, y, z), each tick to its own, carries no field. -/
theorem the_mirror_to_the_corner_east_carries_no_field (L : Fin 3 → V3 → ZMod 4) (f : V3 → Num4 → Num4)
    (hadd : ∀ q u v, f q (add4 u v) = add4 (f q u) (f q v))
    (h1 : ∀ ψ, mapF mirX f (tickThrough 1 (L 1) ψ) = tickThrough 1 (L 1) (mapF mirX f ψ))
    (h0 : ∀ ψ, mapF mirX f (tickThrough 0 (L 0) ψ) = tickThrough 0 (L 0) (mapF mirX f ψ)) (q : V3) (v : Num4) :
    f q v = ⟨0, 0, 0, 0⟩ :=
  keeping_one_axis_and_reversing_another_carries_no_field L mirX mirX_injective f hadd 1 1 0 0 mirX_kept
    mirX_reversed h1 h0 q v

/-- 3. The mirror (x, 1 - y, z), each tick to its own, carries no field. -/
theorem the_mirror_to_the_corner_north_carries_no_field (L : Fin 3 → V3 → ZMod 4) (f : V3 → Num4 → Num4)
    (hadd : ∀ q u v, f q (add4 u v) = add4 (f q u) (f q v))
    (h0 : ∀ ψ, mapF mirY f (tickThrough 0 (L 0) ψ) = tickThrough 0 (L 0) (mapF mirY f ψ))
    (h1 : ∀ ψ, mapF mirY f (tickThrough 1 (L 1) ψ) = tickThrough 1 (L 1) (mapF mirY f ψ)) (q : V3) (v : Num4) :
    f q v = ⟨0, 0, 0, 0⟩ :=
  keeping_one_axis_and_reversing_another_carries_no_field L mirY mirY_injective f hadd 0 0 1 1 mirY_kept
    mirY_reversed h0 h1 q v

end APFOne.AdjacentCorners
