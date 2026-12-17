/-
APF Foundation Ledger — theorem node (Sib, 2026-12-14; not gated, not reviewed)
name: APFSib_other_reflections_only_an_exchange_of_two_axes_restores_the_rounds_order_turning_some_axes_back_carries_no_tick_and_no_exchange_keeps_a_nudge
title: Other reflections: only an exchange of two axes restores the round's order, turning some axes back carries
 no tick, and no exchange keeps a nudge
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed).
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-14 15:05 Pacific (see the definition file). Builds on this packet's no-reversal
 theorems (Part 5) and its undoing theorems (Part 1).
status: PROVED from the definitions named; no input is used. Research, under record 196.
statement: in words.
 1. The order. Undoing the grid's round runs its axes in the order 2 1 0. The relabelings of the three axes that
    take that order to a turn of the round (0 1 2, 1 2 0 or 2 0 1) are exactly the three exchanges of two axes,
    and each is odd: it reverses the cyclic order of the axes. The walk back's coin is row 1587's mirror coin,
    as written there.
 2. Turning axes back. Take a reflection that turns some axes back and keeps another, and a map at each place
    that keeps nought. If the field read through the reflection and the maps carries the tick along the kept
    axis and the tick along an axis turned back, through any links, every map is nought. (Along a kept axis the
    part with the axis of the image comes only from the part with the axis; along an axis turned back it comes
    only from the part against it.)
 3. The other two exchanges. Links kept by the exchange of the first and third axes, or of the second and third,
    turn every square over. Neither exchange keeps the tube form, about any place, with any frame; nor any tube
    form nudged by one quarter turn on any one link. With Part 5: no exchange of two axes, about any place, keeps
    a nudged tube form.
note: What it shows. A reversal of the recipe's kind must bring the undone round's order back, so it relabels the
 axes by an exchange (1), which reverses their cyclic order. Turning one or two axes back is no help at the level
 of a tick (2). And no exchange keeps a nudged world (3). So, among these kinds, one stray link anywhere leaves
 the world with no global reversal, while the local echo of Part 2 still holds wherever no stray link is in reach.
 What it does not show: turning all three axes back (an inversion). Numerically (checks/numerics.out, item 8)
 that is carried tick by tick with flat links by maps that change from place to place, and it is not typed here;
 an inversion keeps the axes' order, so a reversal would still need an exchange, but with it the map of space
 could be a rotation. Nor maps of other shapes, nor anything at scale with many objects. Whether reversing the
 cyclic order of the axes is reversing the hand of row 1587 depends on how the walk back's parts are read (row
 1587, item 7); that is not settled here. No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.Perm
import Definitions.Def_APFSib_OtherReflectionsAxesTurnedBackAFieldReadThroughAReflectionWithAMapAtEachPlaceTheOtherTwoExchangesAndTheRoundsTurns
import Theorems.Thm_APFSib_no_reversal_of_the_tube_forms_kind_undoes_the_nudged_links_the_recipe_works_through_any_links_kept_by_the_exchange_and_the_nudge_is_kept_by_none

set_option autoImplicit false

namespace APFSib.Undoing

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.MarkWorld APFSib.Links

/-! ### 1. Only an exchange of two axes turns the undone round back into a turn of the round -/

/-- The relabelings of the three axes that take the undone round's order, 2 1 0, to a turn of the round are
exactly the three exchanges of two axes. -/
theorem the_relabelings_that_turn_the_undone_round_into_a_turn_of_the_round (σ : Equiv.Perm (Fin 3)) :
    [σ 2, σ 1, σ 0] ∈ roundTurns ↔ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 0 2 ∨ σ = Equiv.swap 1 2 := by
  revert σ
  decide

/-- So every such relabeling is odd: it reverses the cyclic order of the axes. -/
theorem every_relabeling_that_turns_the_undone_round_into_a_turn_of_the_round_is_odd (σ : Equiv.Perm (Fin 3))
    (h : [σ 2, σ 1, σ 0] ∈ roundTurns) : Equiv.Perm.sign σ = -1 := by
  rcases (the_relabelings_that_turn_the_undone_round_into_a_turn_of_the_round σ).1 h with rfl | rfl | rfl <;>
    exact Equiv.Perm.sign_swap (by decide)

/-- The walk back's coin is row 1587's mirror coin, as written there. -/
theorem the_walk_backs_coin_is_the_mirror_coin :
    relayBack = fun q : Num4 => (⟨q.r + q.y, q.x + q.z, q.x - q.z, q.y - q.r⟩ : Num4) := rfl

/-! ### 2. Turning some axes back, and keeping another, carries no tick -/

theorem reflect_behind_kept (flip : Fin 3 → Bool) (k : Fin 3) (hk : flip k = false) (p : V3) :
    reflect flip (behind k p) = behind k (reflect flip p) := by
  rcases k with ⟨_ | _ | _ | n, hn⟩
  · simp [reflect, behind, show flip 0 = false from hk]
  · simp [reflect, behind, show flip 1 = false from hk]
  · simp [reflect, behind, show flip 2 = false from hk]
  · omega

theorem reflect_ahead_kept (flip : Fin 3 → Bool) (k : Fin 3) (hk : flip k = false) (p : V3) :
    reflect flip (ahead k p) = ahead k (reflect flip p) := by
  rcases k with ⟨_ | _ | _ | n, hn⟩
  · simp [reflect, ahead, show flip 0 = false from hk]
  · simp [reflect, ahead, show flip 1 = false from hk]
  · simp [reflect, ahead, show flip 2 = false from hk]
  · omega

theorem reflect_behind_turned (flip : Fin 3 → Bool) (k : Fin 3) (hk : flip k = true) (p : V3) :
    reflect flip (behind k p) = ahead k (reflect flip p) := by
  rcases k with ⟨_ | _ | _ | n, hn⟩
  · ext <;> simp [reflect, behind, ahead, show flip 0 = true from hk]
    ring
  · ext <;> simp [reflect, behind, ahead, show flip 1 = true from hk]
    ring
  · ext <;> simp [reflect, behind, ahead, show flip 2 = true from hk]
    ring
  · omega

theorem reflect_ahead_turned (flip : Fin 3 → Bool) (k : Fin 3) (hk : flip k = true) (p : V3) :
    reflect flip (ahead k p) = behind k (reflect flip p) := by
  rcases k with ⟨_ | _ | _ | n, hn⟩
  · ext <;> simp [reflect, behind, ahead, show flip 0 = true from hk]
    ring
  · ext <;> simp [reflect, behind, ahead, show flip 1 = true from hk]
    ring
  · ext <;> simp [reflect, behind, ahead, show flip 2 = true from hk]
    ring
  · omega

theorem twoAt_first (a b : V3) (u w : Num4) : twoAt a b u w a = u := by
  simp [twoAt]

theorem twoAt_second (a b : V3) (u w : Num4) (h : ¬ (b.x = a.x ∧ b.y = a.y ∧ b.z = a.z)) :
    twoAt a b u w b = w := by
  simp only [twoAt]
  rw [if_neg h]
  simp

theorem ahead_is_not_behind (k : Fin 3) (q : V3) :
    ¬ ((ahead k q).x = (behind k q).x ∧ (ahead k q).y = (behind k q).y ∧ (ahead k q).z = (behind k q).z) := by
  rcases k with ⟨_ | _ | _ | n, hn⟩ <;> simp [ahead, behind] <;> omega

/-- A tick, at one place, of the field holding u just behind it and w just ahead. -/
theorem the_tick_of_two_numbers (k : Fin 3) (lnk : V3 → ZMod 4) (q : V3) (u w : Num4) :
    tickThrough k lnk (twoAt (behind k q) (ahead k q) u w) q =
      trueFrom (iPow (lnk (behind k q)) (relay u)) (iPow (-(lnk q)) (relay w)) := by
  show trueFrom (iPow (lnk (behind k q)) (relay (twoAt (behind k q) (ahead k q) u w (behind k q))))
      (iPow (-(lnk q)) (relay (twoAt (behind k q) (ahead k q) u w (ahead k q)))) = _
  rw [twoAt_first, twoAt_second _ _ _ _ (ahead_is_not_behind k q)]

theorem relay_nought : relay ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by simp [relay]

/-- Any number is the tick, at one place, of a number just behind it and a number just ahead, through any links;
and its part with the axis, or its part against it, alone is the tick with the other number nought. -/
theorem every_number_is_a_tick_of_two (l1 l2 : ZMod 4) (m : Num4) :
    trueFrom (iPow l1 (relay (iPow (-l1) ⟨m.r, m.x, 0, 0⟩))) (iPow (-l2) (relay (iPow l2 ⟨m.y, m.z, 0, 0⟩))) = m ∧
      trueFrom (iPow l1 (relay (iPow (-l1) ⟨m.r, m.x, 0, 0⟩))) (iPow (-l2) (relay ⟨0, 0, 0, 0⟩)) =
        trueFrom m ⟨0, 0, 0, 0⟩ ∧
      trueFrom (iPow l1 (relay ⟨0, 0, 0, 0⟩)) (iPow (-l2) (relay (iPow l2 ⟨m.y, m.z, 0, 0⟩))) =
        trueFrom ⟨0, 0, 0, 0⟩ m := by
  have h1 : iPow l1 (relay (iPow (-l1) ⟨m.r, m.x, 0, 0⟩)) = relay ⟨m.r, m.x, 0, 0⟩ := by
    rw [relay_iPow, iPow_iPow, add_neg_cancel, iPow_zero]
  have h2 : iPow (-l2) (relay (iPow l2 ⟨m.y, m.z, 0, 0⟩)) = relay ⟨m.y, m.z, 0, 0⟩ := by
    rw [relay_iPow, iPow_iPow, neg_add_cancel, iPow_zero]
  rw [h1, h2, relay_nought, iPow_nought, iPow_nought]
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [trueFrom, relay]

/-- No maps, one at each place and each keeping nought, carry the tick along an axis kept and the tick along an
axis turned back, through any links, unless every map is nought. So a reflection that turns some axes back and
keeps another is carried by no maps at each place, through any links. -/
theorem turning_some_axes_back_and_keeping_another_is_carried_by_no_maps (flip : Fin 3 → Bool) (k k' : Fin 3)
    (hk : flip k = false) (hk' : flip k' = true) (L L' : Fin 3 → V3 → ZMod 4) (s : V3 → Num4 → Num4)
    (hs : ∀ p, s p ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩)
    (hK : ∀ ψ, tickThrough k (L' k) (throughReflection flip s ψ) =
      throughReflection flip s (tickThrough k (L k) ψ))
    (hT : ∀ ψ, tickThrough k' (L' k') (throughReflection flip s ψ) =
      throughReflection flip s (tickThrough k' (L k') ψ)) :
    ∀ p m, s p m = ⟨0, 0, 0, 0⟩ := by
  intro p m0
  set q := reflect flip p with hq
  -- the kept axis: the part with the axis of the image depends only on the part with the axis
  have keptW : ∀ m : Num4, (s p m).r = (s p (trueFrom m ⟨0, 0, 0, 0⟩)).r ∧
      (s p m).x = (s p (trueFrom m ⟨0, 0, 0, 0⟩)).x := by
    intro m
    obtain ⟨e1, e2, -⟩ := every_number_is_a_tick_of_two (L k (behind k q)) (L k q) m
    have A := congrFun (hK (twoAt (behind k q) (ahead k q) (iPow (-(L k (behind k q))) ⟨m.r, m.x, 0, 0⟩)
      (iPow (L k q) ⟨m.y, m.z, 0, 0⟩))) p
    have B := congrFun (hK (twoAt (behind k q) (ahead k q) (iPow (-(L k (behind k q))) ⟨m.r, m.x, 0, 0⟩)
      ⟨0, 0, 0, 0⟩)) p
    simp only [throughReflection] at A B
    rw [← hq, the_tick_of_two_numbers, e1] at A
    rw [← hq, the_tick_of_two_numbers, e2] at B
    rw [← A, ← B]
    simp only [tickThrough, trueFrom, throughReflection, reflect_behind_kept flip k hk, ← hq, twoAt_first]
    exact ⟨trivial, trivial⟩
  -- the kept axis: the part against the axis of the image depends only on the part against the axis
  have keptA : ∀ m : Num4, (s p m).y = (s p (trueFrom ⟨0, 0, 0, 0⟩ m)).y ∧
      (s p m).z = (s p (trueFrom ⟨0, 0, 0, 0⟩ m)).z := by
    intro m
    obtain ⟨e1, -, e3⟩ := every_number_is_a_tick_of_two (L k (behind k q)) (L k q) m
    have A := congrFun (hK (twoAt (behind k q) (ahead k q) (iPow (-(L k (behind k q))) ⟨m.r, m.x, 0, 0⟩)
      (iPow (L k q) ⟨m.y, m.z, 0, 0⟩))) p
    have B := congrFun (hK (twoAt (behind k q) (ahead k q) ⟨0, 0, 0, 0⟩
      (iPow (L k q) ⟨m.y, m.z, 0, 0⟩))) p
    simp only [throughReflection] at A B
    rw [← hq, the_tick_of_two_numbers, e1] at A
    rw [← hq, the_tick_of_two_numbers, e3] at B
    rw [← A, ← B]
    simp only [tickThrough, trueFrom, throughReflection, reflect_ahead_kept flip k hk, ← hq,
      twoAt_second _ _ _ _ (ahead_is_not_behind k q)]
    exact ⟨trivial, trivial⟩
  -- the axis turned back: the part with the axis of the image depends only on the part against the axis
  have turnW : ∀ m : Num4, (s p m).r = (s p (trueFrom ⟨0, 0, 0, 0⟩ m)).r ∧
      (s p m).x = (s p (trueFrom ⟨0, 0, 0, 0⟩ m)).x := by
    intro m
    obtain ⟨e1, -, e3⟩ := every_number_is_a_tick_of_two (L k' (behind k' q)) (L k' q) m
    have A := congrFun (hT (twoAt (behind k' q) (ahead k' q) (iPow (-(L k' (behind k' q))) ⟨m.r, m.x, 0, 0⟩)
      (iPow (L k' q) ⟨m.y, m.z, 0, 0⟩))) p
    have B := congrFun (hT (twoAt (behind k' q) (ahead k' q) ⟨0, 0, 0, 0⟩
      (iPow (L k' q) ⟨m.y, m.z, 0, 0⟩))) p
    simp only [throughReflection] at A B
    rw [← hq, the_tick_of_two_numbers, e1] at A
    rw [← hq, the_tick_of_two_numbers, e3] at B
    rw [← A, ← B]
    simp only [tickThrough, trueFrom, throughReflection, reflect_behind_turned flip k' hk', ← hq,
      twoAt_second _ _ _ _ (ahead_is_not_behind k' q)]
    exact ⟨trivial, trivial⟩
  -- the axis turned back: the part against the axis of the image depends only on the part with the axis
  have turnA : ∀ m : Num4, (s p m).y = (s p (trueFrom m ⟨0, 0, 0, 0⟩)).y ∧
      (s p m).z = (s p (trueFrom m ⟨0, 0, 0, 0⟩)).z := by
    intro m
    obtain ⟨e1, e2, -⟩ := every_number_is_a_tick_of_two (L k' (behind k' q)) (L k' q) m
    have A := congrFun (hT (twoAt (behind k' q) (ahead k' q) (iPow (-(L k' (behind k' q))) ⟨m.r, m.x, 0, 0⟩)
      (iPow (L k' q) ⟨m.y, m.z, 0, 0⟩))) p
    have B := congrFun (hT (twoAt (behind k' q) (ahead k' q) (iPow (-(L k' (behind k' q))) ⟨m.r, m.x, 0, 0⟩)
      ⟨0, 0, 0, 0⟩)) p
    simp only [throughReflection] at A B
    rw [← hq, the_tick_of_two_numbers, e1] at A
    rw [← hq, the_tick_of_two_numbers, e2] at B
    rw [← A, ← B]
    simp only [tickThrough, trueFrom, throughReflection, reflect_ahead_turned flip k' hk', ← hq, twoAt_first]
    exact ⟨trivial, trivial⟩
  have z1 : trueFrom ⟨0, 0, 0, 0⟩ (trueFrom m0 ⟨0, 0, 0, 0⟩) = ⟨0, 0, 0, 0⟩ := rfl
  have z2 : trueFrom (trueFrom ⟨0, 0, 0, 0⟩ m0) ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := rfl
  ext
  · rw [(keptW m0).1, (turnW _).1, z1, hs]
  · rw [(keptW m0).2, (turnW _).2, z1, hs]
  · rw [(keptA m0).1, (turnA _).1, z2, hs]
  · rw [(keptA m0).2, (turnA _).2, z2, hs]

/-! ### 3. The other two exchanges keep neither the tube form nor any nudge of it, about any place -/

theorem swapV02_ahead (j : Fin 3) (p : V3) : swapV02 (ahead j p) = ahead (swapAxis02 j) (swapV02 p) := by
  rcases j with ⟨_ | _ | _ | n, hn⟩
  · rfl
  · rfl
  · rfl
  · omega

theorem swapV12_ahead (j : Fin 3) (p : V3) : swapV12 (ahead j p) = ahead (swapAxis12 j) (swapV12 p) := by
  rcases j with ⟨_ | _ | _ | n, hn⟩
  · rfl
  · rfl
  · rfl
  · omega

/-- Links kept by the exchange of the first and third axes turn every square over. -/
theorem links_kept_by_the_exchange_02_turn_every_square_over (L : Fin 3 → V3 → ZMod 4) (g : V3 → ZMod 4)
    (hK : KeptBySwap02 L g) (j k : Fin 3) (p : V3) :
    squareCount L (swapAxis02 j) (swapAxis02 k) (swapV02 p) = -squareCount L j k p := by
  have e : squareCount (swapL02 L) j k p = squareCount L (swapAxis02 j) (swapAxis02 k) (swapV02 p) := by
    simp only [squareCount, swapL02, swapV02_ahead]
  rw [← e]
  have hL : swapL02 L = fun i => turnLinks i g (APFOne.TheHandOfAPlace.negL L i) := by
    funext i q; exact hK i q
  rw [hL, a_change_of_frame_leaves_every_square]
  simp only [squareCount, APFOne.TheHandOfAPlace.negL]
  ring

/-- Links kept by the exchange of the second and third axes turn every square over. -/
theorem links_kept_by_the_exchange_12_turn_every_square_over (L : Fin 3 → V3 → ZMod 4) (g : V3 → ZMod 4)
    (hK : KeptBySwap12 L g) (j k : Fin 3) (p : V3) :
    squareCount L (swapAxis12 j) (swapAxis12 k) (swapV12 p) = -squareCount L j k p := by
  have e : squareCount (swapL12 L) j k p = squareCount L (swapAxis12 j) (swapAxis12 k) (swapV12 p) := by
    simp only [squareCount, swapL12, swapV12_ahead]
  rw [← e]
  have hL : swapL12 L = fun i => turnLinks i g (APFOne.TheHandOfAPlace.negL L i) := by
    funext i q; exact hK i q
  rw [hL, a_change_of_frame_leaves_every_square]
  simp only [squareCount, APFOne.TheHandOfAPlace.negL]
  ring

/-- The exchange of the first and third axes keeps the tube form about no place, with no frame. -/
theorem the_exchange_02_keeps_the_tube_form_about_no_place (c' : V3) (g : V3 → ZMod 4) :
    ¬ KeptBySwap02 (APFOne.TheHandOfAPlace.pullL c' APFOne.TubeForm.tubeFormLinks) g := by
  intro hK
  have h := links_kept_by_the_exchange_02_turn_every_square_over _ g hK 0 1 ⟨-c'.x, -c'.y, 0⟩
  rw [show swapAxis02 0 = 2 from rfl, show swapAxis02 1 = 1 from rfl] at h
  simp [squareCount, swapV02, ahead, APFOne.TheHandOfAPlace.pullL, APFOne.TubeForm.tubeFormLinks,
    APFOne.TheHandOfAPlace.shiftV] at h
  revert h; decide

/-- The exchange of the second and third axes keeps the tube form about no place, with no frame. -/
theorem the_exchange_12_keeps_the_tube_form_about_no_place (c' : V3) (g : V3 → ZMod 4) :
    ¬ KeptBySwap12 (APFOne.TheHandOfAPlace.pullL c' APFOne.TubeForm.tubeFormLinks) g := by
  intro hK
  have h := links_kept_by_the_exchange_12_turn_every_square_over _ g hK 0 1 ⟨-c'.x, -c'.y, 0⟩
  rw [show swapAxis12 0 = 0 from rfl, show swapAxis12 1 = 2 from rfl] at h
  simp [squareCount, swapV12, ahead, APFOne.TheHandOfAPlace.pullL, APFOne.TubeForm.tubeFormLinks,
    APFOne.TheHandOfAPlace.shiftV] at h
  revert h; decide

/-- The exchange of the first and third axes keeps no nudged tube form, about any place, with any frame. -/
theorem the_exchange_02_keeps_no_nudged_tube_form (k0 : Fin 3) (c c' : V3) (g : V3 → ZMod 4) :
    ¬ KeptBySwap02 (APFOne.TheHandOfAPlace.pullL c' (nudgedTube k0 c)) g := by
  intro hK
  obtain ⟨t, ht1, ht2⟩ : ∃ t : ℤ, t + c'.z ≠ c.z ∧ t + c'.x ≠ c.x := by
    by_cases h : c.z - c'.z + 1 + c'.x = c.x
    · exact ⟨c.z - c'.z + 2, by omega, by omega⟩
    · exact ⟨c.z - c'.z + 1, by omega, by omega⟩
  have h := links_kept_by_the_exchange_02_turn_every_square_over _ g hK 0 1 ⟨-c'.x, -c'.y, t⟩
  rw [show swapAxis02 0 = 2 from rfl, show swapAxis02 1 = 1 from rfl] at h
  simp [squareCount, swapV02, ahead, the_nudged_tube_form_read_from_moved_places,
    APFOne.TubeForm.tubeFormLinks, APFOne.TheHandOfAPlace.shiftV, ht1, ht2] at h
  revert h; decide

/-- The exchange of the second and third axes keeps no nudged tube form, about any place, with any frame. -/
theorem the_exchange_12_keeps_no_nudged_tube_form (k0 : Fin 3) (c c' : V3) (g : V3 → ZMod 4) :
    ¬ KeptBySwap12 (APFOne.TheHandOfAPlace.pullL c' (nudgedTube k0 c)) g := by
  intro hK
  obtain ⟨t, ht1, ht2⟩ : ∃ t : ℤ, t + c'.z ≠ c.z ∧ t + c'.y ≠ c.y := by
    by_cases h : c.z - c'.z + 1 + c'.y = c.y
    · exact ⟨c.z - c'.z + 2, by omega, by omega⟩
    · exact ⟨c.z - c'.z + 1, by omega, by omega⟩
  have h := links_kept_by_the_exchange_12_turn_every_square_over _ g hK 0 1 ⟨-c'.x, -c'.y, t⟩
  rw [show swapAxis12 0 = 0 from rfl, show swapAxis12 1 = 2 from rfl] at h
  simp [squareCount, swapV12, ahead, the_nudged_tube_form_read_from_moved_places,
    APFOne.TubeForm.tubeFormLinks, APFOne.TheHandOfAPlace.shiftV, ht1, ht2] at h
  revert h; decide

/-- So no exchange of two axes, about any place, keeps a nudged tube form, with any frame. -/
theorem no_exchange_of_two_axes_keeps_a_nudged_tube_form (k0 : Fin 3) (c c' : V3) (g : V3 → ZMod 4) :
    ¬ KeptByTheSwap (APFOne.TheHandOfAPlace.pullL c' (nudgedTube k0 c)) g ∧
      ¬ KeptBySwap02 (APFOne.TheHandOfAPlace.pullL c' (nudgedTube k0 c)) g ∧
      ¬ KeptBySwap12 (APFOne.TheHandOfAPlace.pullL c' (nudgedTube k0 c)) g :=
  ⟨no_exchange_about_any_place_keeps_a_nudged_tube_form k0 c c' g,
    the_exchange_02_keeps_no_nudged_tube_form k0 c c' g, the_exchange_12_keeps_no_nudged_tube_form k0 c c' g⟩

end APFSib.Undoing
