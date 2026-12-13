/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-12, pass 638; not gated, not reviewed)
name: APFOccupant_with_each_link_acting_as_its_number_the_circles_end_needs_no_walking_back_and_on_a_reversing_link_the_mirrored_back_hop_is_not_the_walk_back_of_the_hop_forward
title: With each link acting as its number, the circle's end needs no walking back; and on a reversing link the
 mirrored back hop is not the walk back of the hop forward
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-12 17:09 Pacific: "Get w next". Record 188 (W in place of hσ): W leaves
 if a hop back across a link is shown to be the walk back of the hop forward (Sib 418; Auditor 134; record 147).
 Built on the circle's end of record (row 777's successor, Sib's TheKnockRespected), the crossings' definitions
 (hopMap, runNum, turnOf) and J3 as ruled in record 143.
status: PROVED (standard axioms).
statement: in words.
 1. A link that acts as its number (crossing it multiplies by the number of the ways it carries) keeps the knock.
 2. (The circle's end with each link acting as its number.) If every link acts as its number and some link meets
    J3, the turns that runs carry come near every point, for every walking back σ whatever: no hσ, no W, no hsize.
 3. On a link that keeps the knock (multiplication by c), the back hop seen through the mirror is multiplication by
    the mirror of c, and that is the walk back of the hop forward for the real score Re(mirror u · w).
 4. On a link that reverses the knock (z ↦ c · mirror z), the walk back of the hop forward for that score is the
    hop forward itself; the back hop seen through the mirror is z ↦ mirror c · mirror z, which is not it (for the
    J3 example's c).
 5. On that reversing link, out and straight back reads c · mirror c (a positive whole number) when walking back is
    the identity, and (mirror c)² when it is the mirror; for the J3 example these differ, and the second is not real.
note: What it shows for W. The circle's end uses walking back only on a reversing link (its statement 4, second
 case); a keeping link reaches every point going forward. On a keeping link the mirror does give the walk back of
 the hop forward (3), but there it is not needed. On a reversing link the walk back of the hop forward is the hop
 itself (4), which is walking back the identity, and then the end fails (the end's statement 7). So "a hop back is
 the walk back of the hop forward" does not give W where W is used: W carries its own content there. Statement 2
 removes the need for walking back altogether if links act as their numbers, which is call 8 read strongly (record
 177: not ruled). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_circles_end_needs_only_respect_for_the_common_knock_when_walking_back_is_the_mirror_and_the_sense_or_a_walking_back_that_changes_something_must_stay
import Theorems.Thm_APFOccupant_J3_as_ruled_in_record_143_some_link_carries_ways_both_sides_surviving_in_unequal_amounts_exactly_when_its_number_never_comes_back_and_the_circles_end_under_it

set_option autoImplicit false

namespace APFOccupant.LinkActsAsItsNumber

open APFOccupant.AnyRings APFOccupant.Crossings APFOriented

/-- 1. A link that acts as its number keeps the knock. -/
theorem a_link_acting_as_its_number_keeps_the_knock {L : Type*} (cross : L → GaussianInt →+ GaussianInt)
    (carried : L → WayN 1 → ℤ) (hact : ∀ l z, cross l z = numN (carried l) 0 * z) (l : L) (z : GaussianInt) :
    cross l (iG * z) = iG * cross l z := by
  rw [hact, hact]; ring

/-- 2. **The circle's end with each link acting as its number:** no walking back is assumed. -/
theorem the_circles_end_with_each_link_acting_as_its_number {L : Type*} (cross : L → GaussianInt →+ GaussianInt)
    (carried : L → WayN 1 → ℤ) (hact : ∀ l z, cross l z = numN (carried l) 0 * z)
    (σ : GaussianInt →+* GaussianInt) (l₀ : L)
    (hJ3 : omult oppN (carried l₀) (0, false, false) ≠ 0 ∧ omult oppN (carried l₀) (0, false, true) ≠ 0 ∧
      omult oppN (carried l₀) (0, false, false) ≠ omult oppN (carried l₀) (0, false, true) ∧
      omult oppN (carried l₀) (0, false, false) ≠ -omult oppN (carried l₀) (0, false, true)) :
    DenseRange (fun w : List (L × Bool) => turnOf (runNum cross σ w)) := by
  have inf := (APFOccupant.J3.J3_exactly_when_the_number_never_comes_back _).1 hJ3
  have step : ∀ h w, runNum cross σ (h :: w) = hopMap cross σ h (runNum cross σ w) := fun _ _ => rfl
  have hrun : ∀ n, runNum cross σ (List.replicate n (l₀, true)) = numN (carried l₀) 0 ^ n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, step, ih, pow_succ]
      simp only [hopMap, if_true]
      rw [hact, mul_comm]
  refine Dense.mono ?_ (APFSib.TheKnockRespected.the_turns_of_the_powers_are_dense _ inf)
  rintro _ ⟨n, rfl⟩
  exact ⟨List.replicate n (l₀, true), by simp only [hrun]⟩

/-- The real score of two numbers: the real part of the mirror of the first times the second. -/
theorem real_score_def (u w : GaussianInt) : (star u * w).re = u.re * w.re + u.im * w.im := by
  simp

/-- 3. On a keeping link, the back hop seen through the mirror is multiplication by the mirror of its number, and
that is the walk back of the hop forward for the real score. -/
theorem on_a_keeping_link_the_mirrored_back_hop_is_the_walk_back {L : Type*} (cross : L → GaussianInt →+ GaussianInt)
    (l : L) (c : GaussianInt) (hc : ∀ z, cross l z = c * z) :
    (∀ z, hopMap cross (starRingEnd GaussianInt) (l, false) z = star c * z) ∧
      ∀ u w, (star (cross l u) * w).re = (star u * hopMap cross (starRingEnd GaussianInt) (l, false) w).re := by
  have hb : ∀ z, hopMap cross (starRingEnd GaussianInt) (l, false) z = star c * z := by
    intro z
    simp only [hopMap, Bool.false_eq_true, if_false, starRingEnd_apply, hc, star_mul, star_star]
    ring
  refine ⟨hb, fun u w => ?_⟩
  rw [hb, hc]
  simp only [star_mul]
  ring_nf

/-- 4. On a reversing link the walk back of the hop forward, for the real score, is the hop itself. -/
theorem on_a_reversing_link_the_walk_back_of_the_hop_is_the_hop (c u w : GaussianInt) :
    (star (c * star u) * w).re = (star u * (c * star w)).re := by
  rw [real_score_def, real_score_def]
  simp; ring

/-- 4'. The back hop seen through the mirror, z ↦ mirror c · mirror z, is not that walk back, for the J3 example's
number. -/
theorem on_a_reversing_link_the_mirrored_back_hop_is_not_the_walk_back :
    let c : GaussianInt := ⟨-32, -96⟩
    ∃ u w : GaussianInt, (star (c * star u) * w).re ≠ (star u * (star c * star w)).re := by
  intro c
  refine ⟨1, ⟨0, 1⟩, ?_⟩
  decide

/-- 5. Out across a reversing link and straight back: c · mirror c when walking back is the identity, (mirror c)²
when it is the mirror. For the J3 example's number these differ, and the second is not real. -/
theorem on_a_reversing_link_out_and_back {L : Type*} (cross : L → GaussianInt →+ GaussianInt) (l : L)
    (c : GaussianInt) (hc : ∀ z, cross l z = c * star z) :
    runNum cross (RingHom.id GaussianInt) [(l, false), (l, true)] = c * star c ∧
      runNum cross (starRingEnd GaussianInt) [(l, false), (l, true)] = star c ^ 2 := by
  constructor
  · show hopMap cross (RingHom.id GaussianInt) (l, false)
        (hopMap cross (RingHom.id GaussianInt) (l, true) (runNum cross (RingHom.id GaussianInt) [])) = _
    simp only [hopMap, if_true, Bool.false_eq_true, if_false, RingHom.id_apply, hc]
    show c * star (c * star 1) = _
    simp only [star_one, mul_one]
  · show hopMap cross (starRingEnd GaussianInt) (l, false)
        (hopMap cross (starRingEnd GaussianInt) (l, true) (runNum cross (starRingEnd GaussianInt) [])) = _
    simp only [hopMap, if_true, Bool.false_eq_true, if_false, starRingEnd_apply, hc]
    show star (c * star (star (c * star 1))) = _
    simp only [star_one, mul_one, star_star, star_mul]
    ring

theorem for_the_J3_example_the_two_out_and_backs_differ :
    let c : GaussianInt := ⟨-32, -96⟩
    c * star c ≠ star c ^ 2 ∧ (star c ^ 2).im ≠ 0 := by
  intro c
  decide

end APFOccupant.LinkActsAsItsNumber
