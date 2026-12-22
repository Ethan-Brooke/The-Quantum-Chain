/-
name: APFBuilder_with_P6_one_unit_held_fixed_on_links_multiplies_again_and_again_any_grouping_is_one_run_and_what_is_missing_at_one_place_is_as_strong_as_the_product
title: With P6 one unit held fixed on links multiplies again and again, any grouping is one run, and what is missing at one place is as strong as the product
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, Closet builder/571 to builder/595 (MSG builder 571 to 595), 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. A link carrying a unit's own ways multiplies by its number each time it is crossed.
 2. The same unit in the state and on two links: both groupings are one run, and turning all three gives -i.
 3. A link carrying the unit never gives the mirrored rule; that takes the mirrored tally.
 4. A tally's two parts are both even or both odd, and the double of every whole Gaussian number is a tally's.
 5. That what two hold is what the one holds, carried across a link carrying what the other holds, says exactly that the
    rule is a fixed number times the product.
note: P6 is used on links. Nothing here says that two occupants at one place are read across one another. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBuilder_OneHeldRingsTallyItsMirrorAndAPairingReadAcrossALink

set_option autoImplicit false

namespace Builder.OneUnitAcross595

open APFOccupant.AnyRings APFOccupant.Crossings

theorem num_eq (t : Tally) : num t =
    ⟨t (0, false, false) + t (0, false, true) - t (0, true, false) - t (0, true, true),
      t (0, false, false) - t (0, false, true) + t (0, true, false) - t (0, true, true)⟩ := by
  unfold num numN
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  apply Zsqrtd.ext <;> simp [APFMark.Inside.signZ] <;> ring

/-- The common knock is multiplication by `i`. -/
theorem num_knocked (t : Tally) : num (knockedN t) = iG * num t := by
  rw [num_eq, num_eq]
  apply Zsqrtd.ext <;> simp [knockedN, iG] <;> ring

theorem num_mirror (t : Tally) : num (mirror t) = star (num t) := by
  rw [num_eq, num_eq]
  apply Zsqrtd.ext <;> simp [mirror] <;> ring

variable {L : Type*} (cross : L → GaussianInt →+ GaussianInt) (carried : L → Tally)
  (hact : ∀ l z, cross l z = num (carried l) * z) (σ : GaussianInt →+* GaussianInt)

/-- One word, read in two groupings: a run of two parts is its first part done after its second. No premise. -/
theorem one_word_two_groupings (w w' : List (L × Bool)) (z : GaussianInt) :
    runMap cross σ (w ++ w') z = runMap cross σ w (runMap cross σ w' z) := by
  induction w with
  | nil => rfl
  | cons h w ih => exact congrArg (hopMap cross σ h) ih

include hact in
/-- P6: the fixed partner is a link that carries the unit, updating the state again and again: `n` crossings multiply by
the unit's number `n` times. -/
theorem the_same_partner_again_and_again (l : L) (T : Tally) (hl : carried l = T) (n : ℕ) (z : GaussianInt) :
    runMap cross σ (List.replicate n (l, true)) z = num T ^ n * z := by
  induction n with
  | zero => simp [runMap]
  | succ n ih =>
    rw [List.replicate_succ]
    show cross l (runMap cross σ (List.replicate n (l, true)) z) = _
    rw [ih, hact, hl, pow_succ]; ring

include hact in
/-- One raw unit in all three positions, on two links and in the state: the run read first as a number, then crossed, and
the crossings done one after the other, are one executed word, with one answer. -/
theorem one_unit_in_three_positions (l l' : L) (T : Tally) (hl : carried l = T) (hl' : carried l' = T) :
    runNum cross σ [(l, true), (l', true)] * num T = num T * num T * num T ∧
      runMap cross σ [(l, true)] (runMap cross σ [(l', true)] (num T)) = num T * num T * num T ∧
      runMap cross σ [(l, true), (l', true)] (num T) = num T * num T * num T := by
  have h : ∀ z, runMap cross σ [(l, true), (l', true)] z = num T * (num T * z) := by
    intro z
    show cross l (cross l' z) = _
    rw [hact, hact, hl, hl']
  refine ⟨?_, ?_, ?_⟩
  · show runMap cross σ [(l, true), (l', true)] 1 * num T = _
    rw [h]; ring
  · show cross l (cross l' (num T)) = _
    rw [hact, hact, hl, hl']; ring
  · rw [h]; ring

/-- Turning all three at once multiplies the answer by `-i`, in either grouping: the Auditor's two response equations. -/
theorem turning_all_three (T : Tally) :
    num (knockedN T) * num (knockedN T) * num (knockedN T) = -(iG * (num T * num T * num T)) := by
  rw [num_knocked]
  have cube : iG * iG * iG = -iG := by decide
  linear_combination (num T) ^ 3 * cube

include hact in
/-- On this domain the reflected rule needs a link that carries another tally: the unit read the other way round. A link
that carries the unit itself never gives it. -/
theorem the_reflected_rule_needs_another_tally (l : L) (a b : Bool) (hl : carried l = unit a b) :
    ¬ ∀ z, cross l z = star (num (unit a b)) * z := by
  intro h
  have e := (hact l 1).symm.trans (h 1)
  rw [hl, mul_one, mul_one] at e
  revert e
  cases a <;> cases b <;> rw [num_eq] <;> decide

include hact in
theorem a_link_carrying_the_mirrored_tally_gives_the_reflected_rule (l : L) (T : Tally) (hl : carried l = mirror T)
    (z : GaussianInt) : cross l z = star (num T) * z := by rw [hact, hl, num_mirror]

/-- A tally's number has its two parts both even or both odd: not every whole Gaussian number is one. -/
theorem a_tallys_number_has_parts_of_one_parity (t : Tally) : ∃ k : ℤ, (num t).re + (num t).im = 2 * k :=
  ⟨t (0, false, false) - t (0, true, true), by rw [num_eq]; ring⟩

/-- The double of every whole Gaussian number is a tally's number. -/
theorem every_double_is_a_tallys (z : GaussianInt) : ∃ t : Tally, num t = z + z := by
  obtain ⟨x, y⟩ := z
  refine ⟨fun v => if v = (0, false, false) then x + y else if v = (0, false, true) then x - y else 0, ?_⟩
  rw [num_eq]
  apply Zsqrtd.ext <;> simp

include hact in
/-- Where every tally is carried by some link, that identification says exactly as much as the product: it is not a weaker
premise. -/
theorem read_across_says_exactly_the_product (full : ∀ S : Tally, ∃ l, carried l = S)
    (B : GaussianInt →+ GaussianInt →+ GaussianInt) :
    ReadAcross cross carried B ↔ ∃ c, ∀ z w, B z w = c * (z * w) := by
  constructor
  · rintro ⟨c, h⟩
    refine ⟨c, fun z w => ?_⟩
    obtain ⟨S, hS⟩ := every_double_is_a_tallys z
    obtain ⟨T, hT⟩ := every_double_is_a_tallys w
    obtain ⟨l, hl⟩ := full S
    have e := h S T l hl
    rw [hact, hl, hS, hT] at e
    simp only [map_add, AddMonoidHom.add_apply] at e
    have four : (4 : GaussianInt) * (B z w - c * (z * w)) = 0 := by linear_combination e
    exact sub_eq_zero.mp ((mul_eq_zero.mp four).resolve_left (by decide))
  · rintro ⟨c, h⟩
    exact ⟨c, fun S T l hl => by rw [h, hact, hl]⟩

end Builder.OneUnitAcross595
