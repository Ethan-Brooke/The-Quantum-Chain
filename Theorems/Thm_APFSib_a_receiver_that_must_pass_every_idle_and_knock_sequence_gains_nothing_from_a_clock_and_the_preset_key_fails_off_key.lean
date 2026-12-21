/-
APF Foundation Ledger — private research, Sib
name: APFSib_a_receiver_that_must_pass_every_idle_and_knock_sequence_gains_nothing_from_a_clock_and_the_preset_key_fails_off_key
title: A receiver that must pass every idle-and-knock sequence gains nothing from a clock, and the preset key fails
 off the key
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author's words (20 Dec): "Isn't the rival just the key?" (20:03), and "Yes" (21:21) to typing the
 every-sequence result with the preset rival as its control. Seeker 327 (serial sweep, one return port); Seeker 328
 (Control328: the preset alternating correction matches the sweep at the same price; Grid328.noSelector).
status: theorems on supplied definitions. Research under record 196; no count change.
statement: in words. A receiver here may read the use number as well as the array it is handed.
 1. (an_offer_left_alone_is_heading_nought, an_offer_knocked_once_is_heading_one) The two offers.
 2. (the_fixed_gate_reads_the_product_of_the_two_headings) The fixed gate returns the sum of the two headings.
 3. (the_plain_panel_reads_the_difference_of_the_two_headings) The plain panel reads their difference.
 4. (turning_both_members_twice_leaves_the_array) A half turn of both members leaves the array as it was.
 5. (on_a_passing_run_each_use_adds_its_offer) On a passing run each use adds its offer to the carried heading.
 6. (a_passing_steered_run_carries_the_knocks_so_far) On a passing steered run the carried heading counts the
    knocks so far.
 7. (a_receiver_that_passes_every_sequence_returns_the_product_at_every_heading_the_carried_ring_can_have) A receiver
    that passes every offer sequence returns the product at use k for either offer and every carried heading up to k.
 8. (from_the_fourth_use_a_receiver_that_passes_every_sequence_returns_the_product_on_every_sign_array) From the
    fourth use on, it returns the product on all sixteen inputs, whatever it reads of the clock.
 9. (from_the_fourth_use_such_a_receiver_is_the_fixed_product_gate_on_every_sign_array) There it is the fixed gate.
 10. (the_fixed_product_gate_passes_every_sequence) The fixed gate, which reads the array alone, passes every one.
 11. (the_preset_rival_passes_the_key_sequence) Control: the preset rival passes the key sequence of the sweep.
 12. (the_preset_rival_fails_the_sequence_that_never_knocks) Control: it fails the sequence that never knocks.
 13. (the_preset_rival_does_not_pass_every_sequence) So it does not pass every sequence.
 14. (off_the_key_the_preset_rival_is_a_half_turn_out) Wherever the offer differs from the key, the rival's return is
    the product turned by a half turn.
note: What it shows. The preset rival is the key: it passes the one sequence it was set for and is a half turn out
 wherever the partner does otherwise. A receiver that must answer the partner's actual offers, whatever they are,
 can take nothing from a clock: from the fourth use every input turns up at every use, and only the fixed gate,
 reading the array alone, passes them all.
 What it does not show. That the duty holds for every sequence; that is a reading of what is on file, for the
 author. The calibration itself (the partner's knock read as the next sign), which stays with P10. A receiver that
 reads past inputs: on every run it passes, each return is the product of its input, by Passes itself. Anything off
 the sign arrays, or for a carried ring that does not start at rest.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheSerialIdleAndKnockRunWithAReceiverThatMayReadAClock

set_option autoImplicit false

namespace APFSib.EverySequence

open APFSib.SettingOffTheArray

/-- 1a. An offer left alone is heading 0. -/
theorem an_offer_left_alone_is_heading_nought : offer 0 = 0 := by decide

/-- 1b. An offer knocked once is heading 1. -/
theorem an_offer_knocked_once_is_heading_one : offer 1 = 1 := by decide

/-- 2. The fixed gate returns the sum of the two headings. -/
theorem the_fixed_gate_reads_the_product_of_the_two_headings (p r : Fin 4) :
    prodOf (signArr p r) = p + r := by
  fin_cases p <;> fin_cases r <;> decide

/-- 3. The plain panel reads the difference of the two headings. -/
theorem the_plain_panel_reads_the_difference_of_the_two_headings (p r : Fin 4) :
    panelOf (signArr p r) = p - r := by
  fin_cases p <;> fin_cases r <;> decide

/-- 4. A half turn of both members leaves the array as it was. -/
theorem turning_both_members_twice_leaves_the_array (p r : Fin 4) :
    signArr (p + 2) (r + 2) = signArr p r := by
  fin_cases p <;> fin_cases r <;> decide

/-- 5. On a passing run each use adds its offer to the carried heading. -/
theorem on_a_passing_run_each_use_adds_its_offer (f : ℕ → Arr → Fin 4) (s : ℕ → Fin 2)
    (h : Passes f s) (k : ℕ) : carried f s (k + 1) = offer (s k) + carried f s k := by
  simp only [carried]
  exact h k

/-- 6. On a passing steered run the carried heading counts the knocks so far. -/
theorem a_passing_steered_run_carries_the_knocks_so_far (f : ℕ → Arr → Fin 4) (n k : ℕ) (b : Fin 2)
    (h : Passes f (steer n k b)) :
    ∀ j : ℕ, j ≤ k → (carried f (steer n k b) j).val = min j n % 4 := by
  intro j
  induction j with
  | zero => intro _; simp [carried]
  | succ j ih =>
    intro hj
    have hjk : j ≠ k := by omega
    have hih := ih (by omega)
    rw [on_a_passing_run_each_use_adds_its_offer f _ h j, Fin.val_add]
    by_cases hjn : j < n
    · have hs : steer n k b j = 1 := by simp [steer, hjk, hjn]
      have ho : (offer (steer n k b j)).val = 1 := by rw [hs]; rfl
      rw [ho, hih]; omega
    · have hs : steer n k b j = 0 := by simp [steer, hjk, hjn]
      have ho : (offer (steer n k b j)).val = 0 := by rw [hs]; rfl
      rw [ho, hih]; omega

/-- 7. A receiver that passes every sequence returns the product at every heading the carried ring can have. -/
theorem a_receiver_that_passes_every_sequence_returns_the_product_at_every_heading_the_carried_ring_can_have
    (f : ℕ → Arr → Fin 4) (hf : ∀ s : ℕ → Fin 2, Passes f s) (k : ℕ) (b : Fin 2) (r : Fin 4)
    (hr : r.val ≤ k) : f k (signArr (offer b) r) = offer b + r := by
  have hc : carried f (steer r.val k b) k = r := by
    apply Fin.ext
    rw [a_passing_steered_run_carries_the_knocks_so_far f r.val k b (hf _) k le_rfl]
    have := r.isLt
    omega
  have hs : steer r.val k b k = b := by simp [steer]
  have h := hf (steer r.val k b) k
  rw [hs, hc] at h
  exact h

/-- 8. From the fourth use on, it returns the product on all sixteen inputs, whatever it reads of the clock. -/
theorem from_the_fourth_use_a_receiver_that_passes_every_sequence_returns_the_product_on_every_sign_array
    (f : ℕ → Arr → Fin 4) (hf : ∀ s : ℕ → Fin 2, Passes f s) (k : ℕ) (hk : 3 ≤ k) (p r : Fin 4) :
    f k (signArr p r) = p + r := by
  have hkey : ∀ (b : Fin 2) (q : Fin 4), f k (signArr (offer b) q) = offer b + q := fun b q =>
    a_receiver_that_passes_every_sequence_returns_the_product_at_every_heading_the_carried_ring_can_have
      f hf k b q (by have := q.isLt; omega)
  have hp : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by fin_cases p <;> decide
  rcases hp with rfl | rfl | rfl | rfl
  · simpa [an_offer_left_alone_is_heading_nought] using hkey 0 r
  · simpa [an_offer_knocked_once_is_heading_one] using hkey 1 r
  · have e : signArr 2 r = signArr (offer 0) (r + 2) := by
      rw [an_offer_left_alone_is_heading_nought]; fin_cases r <;> decide
    rw [e, hkey, an_offer_left_alone_is_heading_nought]; fin_cases r <;> decide
  · have e : signArr 3 r = signArr (offer 1) (r + 2) := by
      rw [an_offer_knocked_once_is_heading_one]; fin_cases r <;> decide
    rw [e, hkey, an_offer_knocked_once_is_heading_one]; fin_cases r <;> decide

/-- 9. From the fourth use on, such a receiver is the fixed product gate on every sign array. -/
theorem from_the_fourth_use_such_a_receiver_is_the_fixed_product_gate_on_every_sign_array
    (f : ℕ → Arr → Fin 4) (hf : ∀ s : ℕ → Fin 2, Passes f s) (k : ℕ) (hk : 3 ≤ k) (p r : Fin 4) :
    f k (signArr p r) = prodOf (signArr p r) := by
  rw [from_the_fourth_use_a_receiver_that_passes_every_sequence_returns_the_product_on_every_sign_array
      f hf k hk p r, the_fixed_gate_reads_the_product_of_the_two_headings]

/-- 10. The fixed gate, which reads the array alone, passes every sequence. -/
theorem the_fixed_product_gate_passes_every_sequence (s : ℕ → Fin 2) :
    Passes (fun _ => prodOf) s := fun _ =>
  the_fixed_gate_reads_the_product_of_the_two_headings _ _

/-- 11. Control: the preset rival passes the key sequence of the sweep. -/
theorem the_preset_rival_passes_the_key_sequence : Passes preset key := by
  intro k
  simp only [preset, the_plain_panel_reads_the_difference_of_the_two_headings]
  generalize offer (key k) = a
  generalize carried preset key k = c
  revert a c
  decide

/-- 12. Control: the preset rival fails the sequence that never knocks. -/
theorem the_preset_rival_fails_the_sequence_that_never_knocks : ¬ Passes preset (fun _ => 0) := by
  intro h
  have h1 := h 1
  revert h1
  decide

/-- 13. So the preset rival does not pass every sequence. -/
theorem the_preset_rival_does_not_pass_every_sequence : ¬ ∀ s : ℕ → Fin 2, Passes preset s :=
  fun h => the_preset_rival_fails_the_sequence_that_never_knocks (h _)

/-- 14. Wherever the offer differs from the key, the rival's return is the product turned by a half turn. -/
theorem off_the_key_the_preset_rival_is_a_half_turn_out (k : ℕ) (b : Fin 2) (hb : b ≠ key k)
    (r : Fin 4) : preset k (signArr (offer b) r) = offer b + r + 2 := by
  have hall : ∀ (x y : Fin 2) (q : Fin 4), x ≠ y →
      offer y + offer y - (offer x - q) = offer x + q + 2 := by decide
  rw [preset, the_plain_panel_reads_the_difference_of_the_two_headings]
  exact hall b (key k) r hb

end APFSib.EverySequence
