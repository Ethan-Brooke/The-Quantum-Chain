/-
APF Foundation Ledger — theorem node (Sib, 2026-12-16; research, record 196)
name: APFSib_the_hand_reversing_the_ticks_shifts_or_reading_the_axes_in_a_mirror_order_turns_the_knock_into_its_reverse_for_every_frame_of_the_relay_or_its_mirror
title: The hand: reversing the tick's shifts, or reading the axes in a mirror order, turns the knock into its reverse,
 for every frame of the relay or its mirror
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to this seat, 2026-12-16 07:44 Pacific: "Keep pushing, let's close the rest of this". Sib 520's
 by-hand step, typed.
status: RESEARCH, record 196. Not of record.
statement: in words.
 1. The hand with the shifts: with the tree's shifts (+1, -1) the walk's three moments multiply to i times the cube's
    cube for every frame of the relay and -i for every frame of its mirror; with the reversed shifts (-1, +1) the
    opposite.
 2. The tree's order of the axes (1, 2, 0) gives the tree's moments.
 3. The hand with the order: for the relay, the moments in each of the three cyclic orders multiply to i times the
    cube's cube, and in each of the other three to -i; for the mirror, the opposite. So a mirror order reverses the
    hand, as Sib 520 said by hand.
note: Statement 3 is typed for the relay and the mirror themselves. For their other frames it is by hand: a frame
 turns each part by its own count and adds a common turn per tick, so all three moments are turned alike and
 multiplied by one common turn, and their product and the cube's cube change alike. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_ticks_form_no_drift_and_something_moving_force_opposite_shifts_the_trees_or_their_reverse_for_every_frame_of_the_relay_or_its_mirror

set_option autoImplicit false

open APFOne.Coins

namespace APFSib.TickForm

/-- 5. The hand, for the relay's frames: the tree's shifts give i, the reversed shifts -i. -/
theorem the_hand_for_the_relays_frames_with_the_trees_shifts_and_their_reverse :
    ∀ u v n : Fin 4,
      mmul (momentS (frame u v n relayM) 1 (-1) 0)
          (mmul (momentS (frame u v n relayM) 1 (-1) 1) (momentS (frame u v n relayM) 1 (-1) 2)) =
        mscal ⟨0, 1⟩ (mpow (moment0 (frame u v n relayM)) 3) ∧
      mmul (momentS (frame u v n relayM) (-1) 1 0)
          (mmul (momentS (frame u v n relayM) (-1) 1 1) (momentS (frame u v n relayM) (-1) 1 2)) =
        mscal ⟨0, -1⟩ (mpow (moment0 (frame u v n relayM)) 3) := by
  decide +kernel

/-- 5. The hand, for the mirror's frames: the tree's shifts give -i, the reversed shifts i. -/
theorem the_hand_for_the_mirrors_frames_with_the_trees_shifts_and_their_reverse :
    ∀ u v n : Fin 4,
      mmul (momentS (frame u v n mirrorM) 1 (-1) 0)
          (mmul (momentS (frame u v n mirrorM) 1 (-1) 1) (momentS (frame u v n mirrorM) 1 (-1) 2)) =
        mscal ⟨0, -1⟩ (mpow (moment0 (frame u v n mirrorM)) 3) ∧
      mmul (momentS (frame u v n mirrorM) (-1) 1 0)
          (mmul (momentS (frame u v n mirrorM) (-1) 1 1) (momentS (frame u v n mirrorM) (-1) 1 2)) =
        mscal ⟨0, 1⟩ (mpow (moment0 (frame u v n mirrorM)) 3) := by
  decide +kernel
/-- 2. The tree's order of the axes gives the tree's moments. -/
theorem the_trees_order_of_the_axes_gives_the_trees_moments (M : M2) :
    momentOrd M 1 2 0 0 = momentX M ∧ momentOrd M 1 2 0 1 = momentY M ∧ momentOrd M 1 2 0 2 = momentZ M :=
  ⟨rfl, rfl, rfl⟩

/-- 3. The hand with the order, for the relay and its mirror. -/
theorem the_hand_with_the_order_of_the_axes_for_the_relay_and_its_mirror :
    ∀ a b c : Fin 3, a ≠ b → b ≠ c → a ≠ c →
      mmul (momentOrd relayM a b c 0) (mmul (momentOrd relayM a b c 1) (momentOrd relayM a b c 2)) =
        mscal (if a = 1 + c ∧ b = 2 + c then ⟨0, 1⟩ else ⟨0, -1⟩) (mpow (mpow relayM 3) 3) ∧
      mmul (momentOrd mirrorM a b c 0) (mmul (momentOrd mirrorM a b c 1) (momentOrd mirrorM a b c 2)) =
        mscal (if a = 1 + c ∧ b = 2 + c then ⟨0, -1⟩ else ⟨0, 1⟩) (mpow (mpow mirrorM 3) 3) := by
  decide +kernel

end APFSib.TickForm
