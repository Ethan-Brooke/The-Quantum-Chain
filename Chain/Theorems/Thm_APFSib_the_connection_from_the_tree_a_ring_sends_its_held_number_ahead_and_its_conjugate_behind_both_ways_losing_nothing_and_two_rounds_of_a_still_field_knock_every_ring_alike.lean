/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-16; not gated, not reviewed)
name: APFSib_the_connection_from_the_tree_a_ring_sends_its_held_number_ahead_and_its_conjugate_behind_both_ways_losing_nothing_and_two_rounds_of_a_still_field_knock_every_ring_alike
title: The connection from the tree: a ring sends its held number ahead and its conjugate behind, both ways, losing
 nothing; and two rounds of a still field knock every ring alike
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 00:01 Pacific: "deriv the connection from our current tree".
status: PROVED (standard axioms), on the tree's own tick (APFPaper6.MarkGrid.tickField) and relay, with call 1's
 reading (a way's two parts are the ring's two outputs) and row 1981's dictionary (B01: a held state is the number
 off both axes that its outputs read).
statement: in words. A ring at a place is read as a way whose two parts are its two outputs (ringWay).
 1. One tick, on any axis, takes a field of rings to: at each place, on the heading with the axis, the two outputs of
    the ring behind, as one Gaussian number; on the heading against it, those of the ring ahead, conjugated.
 2. So for rings at held states, each place receives the held number of the ring behind and the conjugate of the held
    number of the ring ahead: a ring sends its held number ahead and its conjugate behind.
 3. A lone ring reaches its two neighbours and nothing else: one tick puts (x + iy) one place ahead, (x − iy) one
    place behind, and nought everywhere else.
 4. The connection loses nothing: two fields with the same tick are the same field (the tree's back tick, row 484,
    undoes it up to two).
 5. On a still field, the same number at every place, a tick is the relay at every place, on any axis.
 6. Two ticks can take a field of rings off the rings: from every ring at held state 3, two ticks on any axes leave
    (2 + 2i) on the heading with the axis and nought on the heading against it, at every place; nought is no ring's
    held number.
 7. Two rounds of a still field (six ticks, on any axes) are the common knock times eight at every place: each part
    turned by i and scaled by eight.
 8. A part scaled by eight reads the same outputs, so on any heading carrying a held number, two rounds of a still
    field put the next held number, times eight: every ring on every heading is knocked once, at every place alike.
note: What it shows. The tree already joins places, and not through E4's drive slots: the tick carries a place's
 whole number, its with part one step ahead and its against part one step behind, so every place both sends and
 receives (the tree's speed limit, exact single step and back tick are row 484, Sib's grid motion). Read on
 rings, a ring sends its held number ahead and its conjugate behind (2, 3); the connection runs both ways and loses
 nothing (4); for a still field the round drives every ring alike, two rounds to a knock (7, 8), so the drive is the
 world's round, the same at every place, and no ring's rate is halved. This replaces Sib 515's joining through drive
 slots, which is not on the tree: there one bit went one way and each ring ran at half its driver's rate. What it
 does not show. (a) That a field of rings stays a field of rings: after two ticks a part can be nought (6); the
 field is of Gaussian numbers, summed, and a ring reads a place's part only where that part is off both axes. (b)
 What drives the rings when the field is not still; there the round is the walk (rows 1641 to 1648), not one knock.
 (c) Why a way's two parts are the ring's two outputs (call 1, counted under call 8). (d) Why the ring is E4
 (records 104, 201, 205, 214 to 216 select it). No lane. No claim that the transfer is forced, that the carrier gap
 is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_ARingsTwoOutputsAsAWaysTwoPartsTheWithAndAgainstPartsOfAPlacesNumberAndTheConjugate
import Definitions.Def_APFSib_TheRingAndTheNumbersSideBySideAKnockAndTheTwoOutputsReadingsTheWordsThatRunFromEachAndTheNumberEachHeldStateIsReadAs
import Theorems.Thm_APFOne_Sibs_grid_motion_at_nought_links_a_speed_limit_of_one_step_a_tick_the_back_tick_undoes_the_axes_alike_waves_and_their_dispersion_the_weights_flow_and_its_centres_velocity
import Theorems.Thm_APFOne_a_round_of_ticks_is_a_walk_on_the_eight_body_diagonals_the_relay_three_times_is_an_eighth_turn_two_rounds_are_the_knock_and_three_anticommuting_maps_multiply_to_the_knock

set_option autoImplicit false

namespace APFSib.Connection

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFOne.GridMotion APFOne.RoundWalk APFSib.RingAsNumber
open APFPaper6.MarkWorld (relay)

/-- **1.** One tick on a field of rings: the ring behind on the with heading, the ring ahead, conjugated, against. -/
theorem one_tick_on_a_field_of_rings (k : Fin 3) (x y : V3 → ℤ) (p : V3) :
    withPart (tickField k (fun a => ringWay (x a) (y a)) p) = (x (behind k p), y (behind k p)) ∧
      againstPart (tickField k (fun a => ringWay (x a) (y a)) p) =
        conjG (x (ahead k p), y (ahead k p)) := by
  simp [tickField, relay, ringWay, withPart, againstPart, conjG]

/-- **2.** A ring sends its held number ahead and its conjugate behind. -/
theorem a_ring_sends_its_held_number_ahead_and_its_conjugate_behind (k : Fin 3) (c : V3 → Fin 4) (p : V3) :
    withPart (tickField k (fun a => ringWay (heldNumber (c a)).1 (heldNumber (c a)).2) p) =
        heldNumber (c (behind k p)) ∧
      againstPart (tickField k (fun a => ringWay (heldNumber (c a)).1 (heldNumber (c a)).2) p) =
        conjG (heldNumber (c (ahead k p))) := by
  have h := one_tick_on_a_field_of_rings k (fun a => (heldNumber (c a)).1) (fun a => (heldNumber (c a)).2) p
  exact ⟨h.1, h.2⟩

/-- **3.** A lone ring reaches its two neighbours and nothing else. -/
theorem a_lone_ring_reaches_its_two_neighbours_and_nothing_else (k : Fin 3) (c : V3) (x y : ℤ) (p : V3) :
    tickField k (onlyAt c (ringWay x y)) p =
      if p = ahead k c then ⟨x, y, 0, 0⟩ else if p = behind k c then ⟨0, 0, x, -y⟩ else ⟨0, 0, 0, 0⟩ := by
  have hb := (the_part_with_the_axis_goes_one_step_ahead_and_the_part_against_it_one_step_behind k c
    (ringWay x y))
  by_cases h1 : p = ahead k c
  · subst h1
    rw [if_pos rfl, hb.1]
    simp [relay, ringWay]
  · rw [if_neg h1]
    by_cases h2 : p = behind k c
    · subst h2
      rw [if_pos rfl, hb.2]
      simp [relay, ringWay]
    · rw [if_neg h2]
      have hbk : behind k p ≠ c := by
        intro h
        apply h1
        rw [← h, ahead_behind]
      have hak : ahead k p ≠ c := by
        intro h
        apply h2
        rw [← h, behind_ahead]
      simp only [tickField, onlyAt, if_neg hbk, if_neg hak, relay_zero]

/-- **4.** The connection loses nothing: two fields with the same tick are the same field. -/
theorem the_connection_loses_nothing (k : Fin 3) (ψ φ : V3 → Num4) (h : tickField k ψ = tickField k φ) :
    ψ = φ := by
  have h2 := congrArg (backTick k) h
  rw [the_back_tick_undoes_the_tick_up_to_two, the_back_tick_undoes_the_tick_up_to_two] at h2
  funext p
  have hp := congrFun h2 p
  simp only [twice, Num4.mk.injEq] at hp
  obtain ⟨e1, e2, e3, e4⟩ := hp
  ext <;> omega

/-- **5.** On a still field a tick is the relay at every place, on any axis. -/
theorem the_tick_of_a_still_field (k : Fin 3) (q : Num4) :
    tickField k (fun _ => q) = fun _ => relay q := by
  funext p
  rfl

/-- **6.** Two ticks can take a field of rings off the rings. -/
theorem two_ticks_can_take_every_ring_off (k k' : Fin 3) :
    tickField k' (tickField k (fun _ => ringWay 1 1)) = fun _ => ⟨2, 2, 0, 0⟩ := by
  rw [the_tick_of_a_still_field, the_tick_of_a_still_field]
  funext p
  simp [relay, ringWay]

/-- **6b.** Every ring at held state 3 is `ringWay 1 1`, and nought is no ring's held number. -/
theorem every_ring_at_three_and_nought_is_no_held_number :
    heldNumber 3 = (1, 1) ∧ ∀ c : Fin 4, heldNumber c ≠ (0, 0) := by
  refine ⟨rfl, ?_⟩
  decide

/-- **7.** Two rounds of a still field are the common knock times eight at every place, on any axes. -/
theorem two_rounds_of_a_still_field_are_the_knock (q : Num4) (k₁ k₂ k₃ k₄ k₅ k₆ : Fin 3) :
    tickField k₆ (tickField k₅ (tickField k₄ (tickField k₃ (tickField k₂ (tickField k₁ (fun _ => q)))))) =
      fun _ => scaleN 8 (APFSib.Links.iTurn q) := by
  simp only [the_tick_of_a_still_field]
  rw [two_rounds_of_the_relay_are_the_knock_scaled_by_eight]

/-- **7b.** Each part is turned by i and scaled by eight. -/
theorem two_rounds_turn_each_part_by_i (q : Num4) (k₁ k₂ k₃ k₄ k₅ k₆ : Fin 3) (p : V3) :
    withPart (tickField k₆ (tickField k₅ (tickField k₄ (tickField k₃ (tickField k₂
        (tickField k₁ (fun _ => q))))) ) p) =
        (8 * (numKnock (withPart q)).1, 8 * (numKnock (withPart q)).2) ∧
      againstPart (tickField k₆ (tickField k₅ (tickField k₄ (tickField k₃ (tickField k₂
        (tickField k₁ (fun _ => q))))) ) p) =
        (8 * (numKnock (againstPart q)).1, 8 * (numKnock (againstPart q)).2) := by
  rw [two_rounds_of_a_still_field_are_the_knock, the_common_knock]
  simp [scaleN, withPart, againstPart, numKnock]

/-- **8a.** A part scaled by eight reads the same two outputs. -/
theorem scaled_by_eight_reads_the_same (z : ℤ × ℤ) :
    numP (8 * z.1, 8 * z.2) = numP z ∧ numQ (8 * z.1, 8 * z.2) = numQ z := by
  simp only [numP, numQ]
  exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩

/-- **8b.** The knock on a held number is the next held number. -/
theorem the_knock_on_a_held_number (c : Fin 4) : numKnock (heldNumber c) = heldNumber (c + 1) := by
  revert c; decide

/-- **8.** On a heading carrying a held number, two rounds of a still field put the next held number, times eight,
which reads as the next held state: the ring on that heading is knocked once, at every place alike. -/
theorem two_rounds_knock_every_ring_alike (q : Num4) (c d : Fin 4) (hw : withPart q = heldNumber c)
    (ha : againstPart q = heldNumber d) (k₁ k₂ k₃ k₄ k₅ k₆ : Fin 3) (p : V3) :
    let ψ := tickField k₆ (tickField k₅ (tickField k₄ (tickField k₃ (tickField k₂
      (tickField k₁ (fun _ => q))))))
    withPart (ψ p) = (8 * (heldNumber (c + 1)).1, 8 * (heldNumber (c + 1)).2) ∧
      againstPart (ψ p) = (8 * (heldNumber (d + 1)).1, 8 * (heldNumber (d + 1)).2) ∧
      numP (withPart (ψ p)) = ringP (c + 1) ∧ numQ (withPart (ψ p)) = ringQ (c + 1) ∧
      numP (againstPart (ψ p)) = ringP (d + 1) ∧ numQ (againstPart (ψ p)) = ringQ (d + 1) := by
  intro ψ
  have h := two_rounds_turn_each_part_by_i q k₁ k₂ k₃ k₄ k₅ k₆ p
  rw [hw, the_knock_on_a_held_number] at h
  rw [ha, the_knock_on_a_held_number] at h
  have hr : ∀ e : Fin 4, numP (heldNumber e) = ringP e ∧ numQ (heldNumber e) = ringQ e := by decide
  refine ⟨h.1, h.2, ?_, ?_, ?_, ?_⟩
  · rw [h.1, (scaled_by_eight_reads_the_same _).1, (hr _).1]
  · rw [h.1, (scaled_by_eight_reads_the_same _).2, (hr _).2]
  · rw [h.2, (scaled_by_eight_reads_the_same _).1, (hr _).1]
  · rw [h.2, (scaled_by_eight_reads_the_same _).2, (hr _).2]

end APFSib.Connection
