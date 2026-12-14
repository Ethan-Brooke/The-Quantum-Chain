/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-13, pass 674; research, record 196)
name: APFOne_under_the_tube_form_a_map_keeping_every_axis_or_reversing_every_axis_takes_the_origins_corner_to_no_adjacent_corner_so_no_symmetry_of_the_world_does
title: Under the tube form, a map of fields that keeps the direction of every axis, or reverses every one, and keeps the
 knock, carries no field if it takes the origin's corner to an adjacent corner; with pass 671, no symmetry of the world
 takes the origin's corner to an adjacent one
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-13 14:24 Pacific: "Type the other half", on MSG builder 381 (pass 671): the half
 of B5's adjacent corners that pass 671 had by script only, the maps that keep every axis's direction or reverse every
 one. Built on pass 671's map of fields (rows 1514 and 1515), Sib's tick through links, and the tube form as pass 248
 typed it (row 497).
status: PROVED (standard axioms).
statement: in words. Let σ be a one-to-one map of places, π a map of the three axes, and f a map at each place that is
 additive and keeps the knock (f p (iTurn v) = iTurn (f p v)). Write T for the map of fields that reads ψ at σ p and
 applies f p, and suppose T carries the tick along π k through the tube form to the tick along k, for every axis k.
 1. A loop count at the origin's counted square: if the number f p sends ⟨1, 0, 0, 0⟩ to at each place steps from p to
    the place ahead along each axis by a turn, then the turns round the square at the origin must close, or that number
    is nought at the origin.
 2. Keeping: suppose σ takes the line along k through every place to the line along π k through its image, keeping
    direction, for every k. If σ takes the origin to a place whose first two coordinates add to an odd number (an
    adjacent corner's class), f is nought at every place.
 3. Reversing: the same, with every direction reversed.
 4. So no map of fields made of a lattice map of places and a complex-linear map at each place, carrying ticks to ticks
    and keeping the knock, takes the origin's corner to an adjacent corner: a map that keeps some directions and reverses
    others carries no field (pass 671), and one that keeps all or reverses all carries none either (statements 2 and 3).
note: The proof: keeping the knock and the tick along one axis forces the number at each place to step to the place ahead
 by a quarter turn read off the links; round the origin's counted square these turns add to its loop count, one, less
 the loop count round the image square, which is nought at an adjacent corner's square. A turn that is not whole fixes
 only nought. Pass 650's inversion takes the origin to (1, 1, 0) and passes 650 and 671 together give the two orbits of
 the four corners. Research row: not an installed count change (record 196). No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Theorems.Thm_APFOne_a_map_of_fields_keeping_one_axis_and_reversing_another_commutes_with_the_ticks_only_if_it_sends_each_side_to_nought_so_the_four_maps_to_an_adjacent_corner_carry_no_field
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.MarkWorld APFSib.Links APFOne.SibsCarryingByComplexMultiples
  APFOne.TheHandOfAPlace

namespace APFOne.AdjacentCorners

/-! ### 1. Numbers, turns and additive maps -/

theorem add4_nought (X : Num4) : add4 X ⟨0, 0, 0, 0⟩ = X := by
  cases X
  simp [add4]

theorem additive_keeps_nought (g : Num4 → Num4) (hadd : ∀ u v, g (add4 u v) = add4 (g u) (g v)) :
    g ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  have h := hadd ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩
  rw [add4_nought] at h
  have hr := congrArg Num4.r h
  have hx := congrArg Num4.x h
  have hy := congrArg Num4.y h
  have hz := congrArg Num4.z h
  simp only [add4] at hr hx hy hz
  exact Num4.ext (by show (g _).r = 0; omega) (by show (g _).x = 0; omega)
    (by show (g _).y = 0; omega) (by show (g _).z = 0; omega)

theorem additive_scales_nought (g : Num4 → Num4) (hadd : ∀ u v, g (add4 u v) = add4 (g u) (g v)) (u : Num4)
    (hu : g u = ⟨0, 0, 0, 0⟩) (n : ℤ) : g ⟨n * u.r, n * u.x, n * u.y, n * u.z⟩ = ⟨0, 0, 0, 0⟩ := by
  induction n using Int.induction_on with
  | zero =>
    simp only [zero_mul]
    exact additive_keeps_nought g hadd
  | succ i ih =>
    have e : (⟨((i : ℤ) + 1) * u.r, ((i : ℤ) + 1) * u.x, ((i : ℤ) + 1) * u.y, ((i : ℤ) + 1) * u.z⟩ : Num4) =
        add4 ⟨(i : ℤ) * u.r, (i : ℤ) * u.x, (i : ℤ) * u.y, (i : ℤ) * u.z⟩ u := by
      simp only [add4]
      ext <;> ring
    rw [e, hadd, ih, hu, add4_nought]
  | pred i ih =>
    have e : (⟨-(i : ℤ) * u.r, -(i : ℤ) * u.x, -(i : ℤ) * u.y, -(i : ℤ) * u.z⟩ : Num4) =
        add4 ⟨(-(i : ℤ) - 1) * u.r, (-(i : ℤ) - 1) * u.x, (-(i : ℤ) - 1) * u.y, (-(i : ℤ) - 1) * u.z⟩ u := by
      simp only [add4]
      ext <;> ring
    rw [e, hadd, hu, add4_nought] at ih
    exact ih

theorem additive_nought_on_units (g : Num4 → Num4) (hadd : ∀ u v, g (add4 u v) = add4 (g u) (g v))
    (h1 : g ⟨1, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩) (h2 : g ⟨0, 1, 0, 0⟩ = ⟨0, 0, 0, 0⟩)
    (h3 : g ⟨0, 0, 1, 0⟩ = ⟨0, 0, 0, 0⟩) (h4 : g ⟨0, 0, 0, 1⟩ = ⟨0, 0, 0, 0⟩) (v : Num4) :
    g v = ⟨0, 0, 0, 0⟩ := by
  have e : v = add4 (add4 ⟨v.r * 1, v.r * 0, v.r * 0, v.r * 0⟩ ⟨v.x * 0, v.x * 1, v.x * 0, v.x * 0⟩)
      (add4 ⟨v.y * 0, v.y * 0, v.y * 1, v.y * 0⟩ ⟨v.z * 0, v.z * 0, v.z * 0, v.z * 1⟩) := by
    cases v
    simp [add4]
  have k1 := additive_scales_nought g hadd _ h1 v.r
  have k2 := additive_scales_nought g hadd _ h2 v.x
  have k3 := additive_scales_nought g hadd _ h3 v.y
  have k4 := additive_scales_nought g hadd _ h4 v.z
  dsimp only at k1 k2 k3 k4
  rw [e, hadd, hadd, hadd, k1, k2, k3, k4]
  simp [add4]

theorem f_iPow (g : Num4 → Num4) (hk : ∀ v, g (iTurn v) = iTurn (g v)) (n : ZMod 4) (v : Num4) :
    g (iPow n v) = iPow n (g v) := by
  unfold iPow
  exact Function.Semiconj.iterate_right (f := g) hk n.val v

theorem iPow_fixed (n : ZMod 4) (v : Num4) (hn : n ≠ 0) (h : iPow n v = v) : v = ⟨0, 0, 0, 0⟩ := by
  have key : ∀ m : ZMod 4, m ≠ 0 → m = 1 ∨ m = 2 ∨ m = 3 := by decide
  rcases key n hn with rfl | rfl | rfl
  · have e : iPow 1 v = iTurn v := rfl
    rw [e, iTurn_apply] at h
    have h1 := congrArg Num4.r h
    have h2 := congrArg Num4.x h
    have h3 := congrArg Num4.y h
    have h4 := congrArg Num4.z h
    simp only at h1 h2 h3 h4
    exact Num4.ext (by show v.r = 0; omega) (by show v.x = 0; omega) (by show v.y = 0; omega)
      (by show v.z = 0; omega)
  · rw [two_quarter_turns_are_the_sign] at h
    have h1 := congrArg Num4.r h
    have h2 := congrArg Num4.x h
    have h3 := congrArg Num4.y h
    have h4 := congrArg Num4.z h
    simp only at h1 h2 h3 h4
    exact Num4.ext (by show v.r = 0; omega) (by show v.x = 0; omega) (by show v.y = 0; omega)
      (by show v.z = 0; omega)
  · have e : iPow 3 v = iTurn (iTurn (iTurn v)) := rfl
    rw [e, iTurn_apply, iTurn_apply, iTurn_apply] at h
    have h1 := congrArg Num4.r h
    have h2 := congrArg Num4.x h
    have h3 := congrArg Num4.y h
    have h4 := congrArg Num4.z h
    simp only at h1 h2 h3 h4
    exact Num4.ext (by show v.r = 0; omega) (by show v.x = 0; omega) (by show v.y = 0; omega)
      (by show v.z = 0; omega)

theorem solve_iPow (a b : ZMod 4) (u w : Num4) (h : iPow a u = iPow b w) : u = iPow (-a + b) w := by
  rw [iPow_add, ← h, ← iPow_add, neg_add_cancel, APFSib.Links.iPow_zero]

theorem iPow_keepsA (n : ZMod 4) (v : Num4) (hy : v.y = 0) (hz : v.z = 0) :
    (iPow n v).y = 0 ∧ (iPow n v).z = 0 := by
  unfold iPow
  generalize n.val = m
  induction m generalizing v with
  | zero => exact ⟨hy, hz⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact ih (iTurn v) (by rw [iTurn_apply]; simp [hz]) (by rw [iTurn_apply]; simp [hy])

theorem iPow_keepsB (n : ZMod 4) (v : Num4) (hr : v.r = 0) (hx : v.x = 0) :
    (iPow n v).r = 0 ∧ (iPow n v).x = 0 := by
  unfold iPow
  generalize n.val = m
  induction m generalizing v with
  | zero => exact ⟨hr, hx⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact ih (iTurn v) (by rw [iTurn_apply]; simp [hx]) (by rw [iTurn_apply]; simp [hr])

theorem trueFrom_iPow_nought (c : ZMod 4) (Y : Num4) :
    trueFrom (iPow c Y) ⟨0, 0, 0, 0⟩ = iPow c (trueFrom Y ⟨0, 0, 0, 0⟩) := by
  rw [iPow_trueFrom, iPow_zero_num]

theorem trueFrom_nought_iPow (c : ZMod 4) (Y : Num4) :
    trueFrom ⟨0, 0, 0, 0⟩ (iPow c Y) = iPow c (trueFrom ⟨0, 0, 0, 0⟩ Y) := by
  rw [iPow_trueFrom, iPow_zero_num]

theorem trueFrom_nought_nought : trueFrom (⟨0, 0, 0, 0⟩ : Num4) ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := rfl

theorem relay_A (X : Num4) (hy : X.y = 0) (hz : X.z = 0) : trueFrom (relay X) ⟨0, 0, 0, 0⟩ = X := by
  cases X with
  | mk r x y z =>
    simp only at hy hz
    subst hy hz
    simp [relay, trueFrom]

theorem relay_B (X : Num4) (hr : X.r = 0) (hx : X.x = 0) : trueFrom ⟨0, 0, 0, 0⟩ (relay X) = iPow 3 X := by
  rw [show iPow 3 X = iTurn (iTurn (iTurn X)) from rfl, iTurn_apply, iTurn_apply, iTurn_apply]
  cases X with
  | mk r x y z =>
    simp only at hr hx
    subst hr hx
    simp [relay, trueFrom]

theorem behind_of_ahead (k : Fin 3) (p : V3) : behind k (ahead k p) = p := by
  fin_cases k <;> simp [behind, ahead]

/-! ### 2. Spreading from the origin, and the origin's counted square -/

theorem spread (Z : V3 → Prop) (h0 : Z ⟨0, 0, 0⟩) (h : ∀ k p, Z (ahead k p) ↔ Z p) : ∀ p, Z p := by
  have hx : ∀ x : ℤ, Z ⟨x, 0, 0⟩ := by
    intro x
    induction x using Int.induction_on with
    | zero => exact h0
    | succ i ih => exact (h 0 ⟨i, 0, 0⟩).2 ih
    | pred i ih =>
      have e : ahead 0 ⟨-(i : ℤ) - 1, 0, 0⟩ = ⟨-(i : ℤ), 0, 0⟩ := by
        show (⟨-(i : ℤ) - 1 + 1, 0, 0⟩ : V3) = _
        congr 1
        ring
      exact (h 0 _).1 (by rw [e]; exact ih)
  have hy : ∀ x y : ℤ, Z ⟨x, y, 0⟩ := by
    intro x y
    induction y using Int.induction_on with
    | zero => exact hx x
    | succ i ih => exact (h 1 ⟨x, i, 0⟩).2 ih
    | pred i ih =>
      have e : ahead 1 ⟨x, -(i : ℤ) - 1, 0⟩ = ⟨x, -(i : ℤ), 0⟩ := by
        show (⟨x, -(i : ℤ) - 1 + 1, 0⟩ : V3) = _
        congr 1
        ring
      exact (h 1 _).1 (by rw [e]; exact ih)
  have hz : ∀ x y z : ℤ, Z ⟨x, y, z⟩ := by
    intro x y z
    induction z using Int.induction_on with
    | zero => exact hy x y
    | succ i ih => exact (h 2 ⟨x, y, i⟩).2 ih
    | pred i ih =>
      have e : ahead 2 ⟨x, y, -(i : ℤ) - 1⟩ = ⟨x, y, -(i : ℤ)⟩ := by
        show (⟨x, y, -(i : ℤ) - 1 + 1⟩ : V3) = _
        congr 1
        ring
      exact (h 2 _).1 (by rw [e]; exact ih)
  intro p
  exact hz p.x p.y p.z

/-- 1. Round the origin's counted square the turns must close, or the number is nought there. -/
theorem the_turns_round_the_origins_square_close_or_the_number_is_nought (X : V3 → Num4)
    (E : Fin 3 → V3 → ZMod 4) (h : ∀ k p, X (ahead k p) = iPow (E k p) (X p))
    (hne : E 0 ⟨0, 0, 0⟩ + E 1 (ahead 0 ⟨0, 0, 0⟩) ≠ E 1 ⟨0, 0, 0⟩ + E 0 (ahead 1 ⟨0, 0, 0⟩)) :
    X ⟨0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  have hc : ahead 1 (ahead 0 (⟨0, 0, 0⟩ : V3)) = ahead 0 (ahead 1 ⟨0, 0, 0⟩) := rfl
  have hb := h 0 ⟨0, 0, 0⟩
  have hd := h 1 ⟨0, 0, 0⟩
  have hcb := h 1 (ahead 0 ⟨0, 0, 0⟩)
  have hcd := h 0 (ahead 1 ⟨0, 0, 0⟩)
  rw [hb, ← iPow_add] at hcb
  rw [hd, ← iPow_add] at hcd
  rw [hc] at hcb
  rw [hcb] at hcd
  have e := solve_iPow _ _ _ _ hcd
  refine iPow_fixed _ _ ?_ e.symm
  intro h0
  apply hne
  linear_combination -h0

/-! ### 3. The tube form's loop counts -/

theorem tubeLinks_int (k : Fin 3) (p : V3) :
    tubeLinks k p = ((if k = 1 ∧ p.y % 2 = 0 then (p.x + 1) / 2 else 0 : ℤ) : ZMod 4) := by
  unfold tubeLinks
  split_ifs <;> simp

theorem cast_loop (i1 i2 i3 i4 i5 i6 i7 i8 : ℤ) (hI : (-i1 + i2) + (-i3 + i4) - ((-i5 + i6) + (-i7 + i8)) = 1) :
    (-(i1 : ZMod 4) + i2) + (-(i3 : ZMod 4) + i4) ≠ (-(i5 : ZMod 4) + i6) + (-(i7 : ZMod 4) + i8) := by
  intro hZ
  have h1 : ((((-i1 + i2) + (-i3 + i4) - ((-i5 + i6) + (-i7 + i8)) : ℤ)) : ZMod 4) = 1 := by
    rw [hI]
    simp
  push_cast at h1
  have h2 : (1 : ZMod 4) = 0 := by linear_combination -h1 + hZ
  exact absurd h2 (by decide)

/-- Keeping every direction: the turns round the origin's square fail to close at an adjacent corner's image. -/
theorem keeping_the_turns_fail_to_close (a b : Fin 3) (s : V3) (hs : (s.x + s.y) % 2 = 1) :
    (-(tubeLinks a s) + tubeLinks 0 ⟨0, 0, 0⟩) + (-(tubeLinks b (ahead a s)) + tubeLinks 1 (ahead 0 ⟨0, 0, 0⟩)) ≠
      (-(tubeLinks b s) + tubeLinks 1 ⟨0, 0, 0⟩) + (-(tubeLinks a (ahead b s)) + tubeLinks 0 (ahead 1 ⟨0, 0, 0⟩)) := by
  simp only [tubeLinks_int]
  apply cast_loop
  fin_cases a <;> fin_cases b <;> simp [ahead] <;> split_ifs <;> omega

theorem cast_loop_rev (i1 i2 i3 i4 i5 i6 i7 i8 : ℤ) (hI : (i1 + i2 + i3 + i4) - (i5 + i6 + i7 + i8) = 1) :
    (-(-(i1 : ZMod 4) + 3) + i2) + (-(-(i3 : ZMod 4) + 3) + i4) ≠
      (-(-(i5 : ZMod 4) + 3) + i6) + (-(-(i7 : ZMod 4) + 3) + i8) := by
  intro hZ
  have h1 : ((((i1 + i2 + i3 + i4) - (i5 + i6 + i7 + i8)) : ℤ) : ZMod 4) = 1 := by
    rw [hI]
    simp
  push_cast at h1
  have h2 : (1 : ZMod 4) = 0 := by linear_combination -h1 + hZ
  exact absurd h2 (by decide)

/-- Reversing every direction: the same. -/
theorem reversing_the_turns_fail_to_close (a b : Fin 3) (s : V3) (hs : (s.x + s.y) % 2 = 1) :
    (-(-(tubeLinks 0 ⟨0, 0, 0⟩) + 3) + tubeLinks a (behind a s)) +
        (-(-(tubeLinks 1 (ahead 0 ⟨0, 0, 0⟩)) + 3) + tubeLinks b (behind b (behind a s))) ≠
      (-(-(tubeLinks 1 ⟨0, 0, 0⟩) + 3) + tubeLinks b (behind b s)) +
        (-(-(tubeLinks 0 (ahead 1 ⟨0, 0, 0⟩)) + 3) + tubeLinks a (behind a (behind b s))) := by
  simp only [tubeLinks_int]
  apply cast_loop_rev
  fin_cases a <;> fin_cases b <;> simp [behind, ahead] <;> split_ifs <;> omega

/-! ### 4. Keeping every direction -/

theorem kept_X (σ : V3 → V3) (hσ : Function.Injective σ) (π : Fin 3 → Fin 3) (f : V3 → Num4 → Num4)
    (hf0 : ∀ q, f q ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩) (hknock : ∀ q v, f q (iTurn v) = iTurn (f q v))
    (hk : ∀ k p, σ (behind k p) = behind (π k) (σ p) ∧ σ (ahead k p) = ahead (π k) (σ p))
    (hc : ∀ k ψ, mapF σ f (tickThrough (π k) (tubeLinks (π k)) ψ) = tickThrough k (tubeLinks k) (mapF σ f ψ))
    (k : Fin 3) (p : V3) :
    iPow (tubeLinks (π k) (σ (behind k p))) (f p ⟨1, 0, 0, 0⟩) =
      iPow (tubeLinks k (behind k p)) (trueFrom (relay (f (behind k p) ⟨1, 0, 0, 0⟩)) ⟨0, 0, 0, 0⟩) := by
  have hne : σ (ahead k p) ≠ σ (behind k p) := fun h => behind_ne_ahead k p (hσ h).symm
  have e := congrFun (hc k (onlyAt (σ (behind k p)) ⟨1, 0, 0, 0⟩)) p
  simp only [mapF, tickThrough, onlyAt, ← (hk k p).1, ← (hk k p).2, if_neg hne, ↓reduceIte] at e
  simp only [hf0, relay_nought, iPow_zero_num] at e
  rw [trueFrom_iPow_nought, trueFrom_iPow_nought, relay_with 1 0, f_iPow (f p) (hknock p)] at e
  exact e

theorem kept_Y (σ : V3 → V3) (hσ : Function.Injective σ) (π : Fin 3 → Fin 3) (f : V3 → Num4 → Num4)
    (hf0 : ∀ q, f q ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩) (hknock : ∀ q v, f q (iTurn v) = iTurn (f q v))
    (hk : ∀ k p, σ (behind k p) = behind (π k) (σ p) ∧ σ (ahead k p) = ahead (π k) (σ p))
    (hc : ∀ k ψ, mapF σ f (tickThrough (π k) (tubeLinks (π k)) ψ) = tickThrough k (tubeLinks k) (mapF σ f ψ))
    (k : Fin 3) (p : V3) :
    iPow (-(tubeLinks (π k) (σ p))) (f p ⟨0, 0, 1, 0⟩) =
      iPow (-(tubeLinks k p)) (trueFrom ⟨0, 0, 0, 0⟩ (relay (f (ahead k p) ⟨1, 0, 0, 0⟩))) := by
  have hne' : σ (behind k p) ≠ σ (ahead k p) := fun h => behind_ne_ahead k p (hσ h)
  have e := congrFun (hc k (onlyAt (σ (ahead k p)) ⟨1, 0, 0, 0⟩)) p
  simp only [mapF, tickThrough, onlyAt, ← (hk k p).1, ← (hk k p).2, if_neg hne', ↓reduceIte] at e
  simp only [hf0, relay_nought, iPow_zero_num] at e
  rw [trueFrom_nought_iPow, trueFrom_nought_iPow, relay_against 1 0, f_iPow (f p) (hknock p)] at e
  exact e

theorem the_last_units (f : Num4 → Num4) (hadd : ∀ u v, f (add4 u v) = add4 (f u) (f v))
    (hknock : ∀ v, f (iTurn v) = iTurn (f v)) (h1 : f ⟨1, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩)
    (h3 : f ⟨0, 0, 1, 0⟩ = ⟨0, 0, 0, 0⟩) (v : Num4) : f v = ⟨0, 0, 0, 0⟩ := by
  have e2 : (⟨0, 1, 0, 0⟩ : Num4) = iTurn ⟨1, 0, 0, 0⟩ := by
    rw [iTurn_apply]
    simp
  have e4 : (⟨0, 0, 0, 1⟩ : Num4) = iTurn ⟨0, 0, 1, 0⟩ := by
    rw [iTurn_apply]
    simp
  have hz : iTurn (⟨0, 0, 0, 0⟩ : Num4) = ⟨0, 0, 0, 0⟩ := by
    rw [iTurn_apply]
    simp
  refine additive_nought_on_units f hadd h1 ?_ h3 ?_ v
  · rw [e2, hknock, h1, hz]
  · rw [e4, hknock, h3, hz]

/-- 2. Keeping every direction, a map that takes the origin to an adjacent corner's class carries no field. -/
theorem keeping_every_direction_to_an_adjacent_corner_carries_no_field (σ : V3 → V3) (hσ : Function.Injective σ)
    (π : Fin 3 → Fin 3) (f : V3 → Num4 → Num4) (hadd : ∀ q u v, f q (add4 u v) = add4 (f q u) (f q v))
    (hknock : ∀ q v, f q (iTurn v) = iTurn (f q v))
    (hk : ∀ k p, σ (behind k p) = behind (π k) (σ p) ∧ σ (ahead k p) = ahead (π k) (σ p))
    (hc : ∀ k ψ, mapF σ f (tickThrough (π k) (tubeLinks (π k)) ψ) = tickThrough k (tubeLinks k) (mapF σ f ψ))
    (hs : ((σ ⟨0, 0, 0⟩).x + (σ ⟨0, 0, 0⟩).y) % 2 = 1) (q : V3) (v : Num4) : f q v = ⟨0, 0, 0, 0⟩ := by
  have hf0 : ∀ q, f q ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := fun q => additive_keeps_nought (f q) (hadd q)
  have hXA : ∀ p, (f p ⟨1, 0, 0, 0⟩).y = 0 ∧ (f p ⟨1, 0, 0, 0⟩).z = 0 := by
    intro p
    rw [solve_iPow _ _ _ _ (kept_X σ hσ π f hf0 hknock hk hc 0 p)]
    exact iPow_keepsA _ _ rfl rfl
  have hedge : ∀ k a, f (ahead k a) ⟨1, 0, 0, 0⟩ =
      iPow (-(tubeLinks (π k) (σ a)) + tubeLinks k a) (f a ⟨1, 0, 0, 0⟩) := by
    intro k a
    have e := solve_iPow _ _ _ _ (kept_X σ hσ π f hf0 hknock hk hc k (ahead k a))
    rw [behind_of_ahead, relay_A _ (hXA a).1 (hXA a).2] at e
    exact e
  have hne : (-(tubeLinks (π 0) (σ ⟨0, 0, 0⟩)) + tubeLinks 0 ⟨0, 0, 0⟩) +
        (-(tubeLinks (π 1) (σ (ahead 0 ⟨0, 0, 0⟩))) + tubeLinks 1 (ahead 0 ⟨0, 0, 0⟩)) ≠
      (-(tubeLinks (π 1) (σ ⟨0, 0, 0⟩)) + tubeLinks 1 ⟨0, 0, 0⟩) +
        (-(tubeLinks (π 0) (σ (ahead 1 ⟨0, 0, 0⟩))) + tubeLinks 0 (ahead 1 ⟨0, 0, 0⟩)) := by
    rw [(hk 0 ⟨0, 0, 0⟩).2, (hk 1 ⟨0, 0, 0⟩).2]
    exact keeping_the_turns_fail_to_close (π 0) (π 1) (σ ⟨0, 0, 0⟩) hs
  have h0 := the_turns_round_the_origins_square_close_or_the_number_is_nought (fun p => f p ⟨1, 0, 0, 0⟩)
    (fun k a => -(tubeLinks (π k) (σ a)) + tubeLinks k a) hedge hne
  have hX : ∀ p, f p ⟨1, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ :=
    spread (fun p => f p ⟨1, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩) h0 (fun k p => by
      show f (ahead k p) ⟨1, 0, 0, 0⟩ = _ ↔ _
      rw [hedge k p]
      exact iPow_eq_zero_iff _ _)
  have hY : ∀ p, f p ⟨0, 0, 1, 0⟩ = ⟨0, 0, 0, 0⟩ := by
    intro p
    have e := kept_Y σ hσ π f hf0 hknock hk hc 0 p
    rw [hX, relay_nought, trueFrom_nought_nought, iPow_zero_num] at e
    exact (iPow_eq_zero_iff _ _).1 e
  exact the_last_units (f q) (hadd q) (hknock q) (hX q) (hY q) v

/-! ### 5. Reversing every direction -/

theorem rev_X (σ : V3 → V3) (hσ : Function.Injective σ) (π : Fin 3 → Fin 3) (f : V3 → Num4 → Num4)
    (hf0 : ∀ q, f q ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩) (hknock : ∀ q v, f q (iTurn v) = iTurn (f q v))
    (hr : ∀ k p, σ (behind k p) = ahead (π k) (σ p) ∧ σ (ahead k p) = behind (π k) (σ p))
    (hc : ∀ k ψ, mapF σ f (tickThrough (π k) (tubeLinks (π k)) ψ) = tickThrough k (tubeLinks k) (mapF σ f ψ))
    (k : Fin 3) (p : V3) :
    iPow (tubeLinks (π k) (σ (ahead k p))) (f p ⟨1, 0, 0, 0⟩) =
      iPow (-(tubeLinks k p)) (trueFrom ⟨0, 0, 0, 0⟩ (relay (f (ahead k p) ⟨1, 0, 0, 0⟩))) := by
  have hne' : σ (behind k p) ≠ σ (ahead k p) := fun h => behind_ne_ahead k p (hσ h)
  have e := congrFun (hc k (onlyAt (σ (ahead k p)) ⟨1, 0, 0, 0⟩)) p
  simp only [mapF, tickThrough, onlyAt, ← (hr k p).1, ← (hr k p).2, if_neg hne', ↓reduceIte] at e
  simp only [hf0, relay_nought, iPow_zero_num] at e
  rw [trueFrom_iPow_nought, relay_with 1 0, f_iPow (f p) (hknock p), trueFrom_nought_iPow] at e
  exact e

theorem rev_Y (σ : V3 → V3) (hσ : Function.Injective σ) (π : Fin 3 → Fin 3) (f : V3 → Num4 → Num4)
    (hf0 : ∀ q, f q ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩) (hknock : ∀ q v, f q (iTurn v) = iTurn (f q v))
    (hr : ∀ k p, σ (behind k p) = ahead (π k) (σ p) ∧ σ (ahead k p) = behind (π k) (σ p))
    (hc : ∀ k ψ, mapF σ f (tickThrough (π k) (tubeLinks (π k)) ψ) = tickThrough k (tubeLinks k) (mapF σ f ψ))
    (k : Fin 3) (p : V3) :
    iPow (-(tubeLinks (π k) (σ p))) (f p ⟨0, 0, 1, 0⟩) =
      iPow (tubeLinks k (behind k p)) (trueFrom (relay (f (behind k p) ⟨1, 0, 0, 0⟩)) ⟨0, 0, 0, 0⟩) := by
  have hne : σ (ahead k p) ≠ σ (behind k p) := fun h => behind_ne_ahead k p (hσ h).symm
  have e := congrFun (hc k (onlyAt (σ (behind k p)) ⟨1, 0, 0, 0⟩)) p
  simp only [mapF, tickThrough, onlyAt, ← (hr k p).1, ← (hr k p).2, if_neg hne, ↓reduceIte] at e
  simp only [hf0, relay_nought, iPow_zero_num] at e
  rw [trueFrom_nought_iPow, relay_against 1 0, f_iPow (f p) (hknock p), trueFrom_iPow_nought] at e
  exact e

/-- 3. Reversing every direction, a map that takes the origin to an adjacent corner's class carries no field. -/
theorem reversing_every_direction_to_an_adjacent_corner_carries_no_field (σ : V3 → V3)
    (hσ : Function.Injective σ) (π : Fin 3 → Fin 3) (f : V3 → Num4 → Num4)
    (hadd : ∀ q u v, f q (add4 u v) = add4 (f q u) (f q v)) (hknock : ∀ q v, f q (iTurn v) = iTurn (f q v))
    (hr : ∀ k p, σ (behind k p) = ahead (π k) (σ p) ∧ σ (ahead k p) = behind (π k) (σ p))
    (hc : ∀ k ψ, mapF σ f (tickThrough (π k) (tubeLinks (π k)) ψ) = tickThrough k (tubeLinks k) (mapF σ f ψ))
    (hs : ((σ ⟨0, 0, 0⟩).x + (σ ⟨0, 0, 0⟩).y) % 2 = 1) (q : V3) (v : Num4) : f q v = ⟨0, 0, 0, 0⟩ := by
  have hf0 : ∀ q, f q ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := fun q => additive_keeps_nought (f q) (hadd q)
  have hXB : ∀ p, (f p ⟨1, 0, 0, 0⟩).r = 0 ∧ (f p ⟨1, 0, 0, 0⟩).x = 0 := by
    intro p
    rw [solve_iPow _ _ _ _ (rev_X σ hσ π f hf0 hknock hr hc 0 p)]
    exact iPow_keepsB _ _ rfl rfl
  have hedge : ∀ k a, f (ahead k a) ⟨1, 0, 0, 0⟩ =
      iPow (-(-(tubeLinks k a) + 3) + tubeLinks (π k) (σ (ahead k a))) (f a ⟨1, 0, 0, 0⟩) := by
    intro k a
    have e := rev_X σ hσ π f hf0 hknock hr hc k a
    rw [relay_B _ (hXB (ahead k a)).1 (hXB (ahead k a)).2, ← iPow_add] at e
    exact solve_iPow _ _ _ _ e.symm
  have hne : (-(-(tubeLinks 0 ⟨0, 0, 0⟩) + 3) + tubeLinks (π 0) (σ (ahead 0 ⟨0, 0, 0⟩))) +
        (-(-(tubeLinks 1 (ahead 0 ⟨0, 0, 0⟩)) + 3) + tubeLinks (π 1) (σ (ahead 1 (ahead 0 ⟨0, 0, 0⟩)))) ≠
      (-(-(tubeLinks 1 ⟨0, 0, 0⟩) + 3) + tubeLinks (π 1) (σ (ahead 1 ⟨0, 0, 0⟩))) +
        (-(-(tubeLinks 0 (ahead 1 ⟨0, 0, 0⟩)) + 3) + tubeLinks (π 0) (σ (ahead 0 (ahead 1 ⟨0, 0, 0⟩)))) := by
    rw [(hr 1 (ahead 0 ⟨0, 0, 0⟩)).2, (hr 0 (ahead 1 ⟨0, 0, 0⟩)).2, (hr 0 ⟨0, 0, 0⟩).2, (hr 1 ⟨0, 0, 0⟩).2]
    exact reversing_the_turns_fail_to_close (π 0) (π 1) (σ ⟨0, 0, 0⟩) hs
  have h0 := the_turns_round_the_origins_square_close_or_the_number_is_nought (fun p => f p ⟨1, 0, 0, 0⟩)
    (fun k a => -(-(tubeLinks k a) + 3) + tubeLinks (π k) (σ (ahead k a))) hedge hne
  have hX : ∀ p, f p ⟨1, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ :=
    spread (fun p => f p ⟨1, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩) h0 (fun k p => by
      show f (ahead k p) ⟨1, 0, 0, 0⟩ = _ ↔ _
      rw [hedge k p]
      exact iPow_eq_zero_iff _ _)
  have hY : ∀ p, f p ⟨0, 0, 1, 0⟩ = ⟨0, 0, 0, 0⟩ := by
    intro p
    have e := rev_Y σ hσ π f hf0 hknock hr hc 0 p
    rw [hX, relay_nought, trueFrom_nought_nought, iPow_zero_num] at e
    exact (iPow_eq_zero_iff _ _).1 e
  exact the_last_units (f q) (hadd q) (hknock q) (hX q) (hY q) v

end APFOne.AdjacentCorners
