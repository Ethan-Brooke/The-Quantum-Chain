/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-14, pass 732; research, record 196)
name: APFOne_RK1s_converse_fails_for_a_way_alone_the_walk_keeps_a_partner_conjugated_with_the_part_against_turned_over_no_count_tells_them_apart_though_their_matrices_differ
title: RK1's converse fails for a way alone: the walk keeps a partner, conjugated with the part against turned over,
 and no count tells them apart, though their matrices differ
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-14 12:27 Pacific: "finish it", of the converse left open by row 1591 (that
 numbers of different matrices are different objects). Built on row 1591, the grid world (Def_APFPaper6_MarksOnTheGrid:
 tickField, onlyAt) and the definitions of this pass.
status: PROVED (standard axioms).
statement: in words. The partner of a number, at a power n of the knock, is the number with both parts conjugated
 and knocked n times, the part against the axis then turned over. A place's sum of coordinates is counted round four.
 1. to 5. Lemmas: two knocks turn a unit over; the relay of a partner is the partner of the relay, at the same power
    on the heading with the axis and two powers on against it; a step ahead or behind moves a place's sum by one;
    the knock's powers are units.
 6. A tick keeps the partnership: if one field is the other's partner at every place, at the power the place's sum
    gives plus m, so are the fields one tick on, at m minus one.
 7. So does any run of ticks, along any axes.
 8. A partner weighs the same on each heading.
 9. A way alone at the origin and its partner alone there weigh the same on each heading at every place after
    every run of ticks.
 10. The partner keeps a number's two weights and the corner's second count, and turns the corner's first count
    over.
 11. (1, 1) and its partner (1, minus 1) make different matrices, yet no count of the walk from either, alone, tells
    them apart.
note: What it shows. Row 1591 showed a way's object at a place is no finer than its matrix. The converse fails for a
 way alone. The walk has a hidden symmetry, conjugation with a knock that goes with the place's sum of coordinates, and it
 keeps every count on every heading at every place, so it keeps every making's side too. Under it the corner's first
 count is turned over and nothing else is. By B01, a way alone and its partner are one object although their
 matrices differ. So RK1, said of a way alone, reads one sign more than any record of the walk does: the sign of the
 corner's first count. The object of a way alone is its matrix taken with its partner's. Not shown: whether ways that
 meet read that sign of one way relative to another; the partner applied to every way at once is still a symmetry,
 so a sign common to the whole world is not read. Nothing here says a weight or a count is a probability. Research
 row: not an installed count change (record 196). No lane. No claim that the transfer is forced, that the carrier gap
 is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheWalkPartnerOfAWaysNumberBothPartsConjugatedAndKnockedThePartAgainstTurnedOverAndTicksAlongAListOfAxes
import Theorems.Thm_APFOne_RK1_derived_a_word_acts_on_a_ways_matrix_by_conjugation_every_count_reads_the_number_only_through_it_so_by_B01_numbers_of_one_matrix_are_one_object
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.TwoWays

namespace APFOne.WalkPartner

/-- 1. Two more knocks turn the unit over. -/
theorem ph_add_two (n : ZMod 4) : ph (n + 2) = (-(ph n).1, -(ph n).2) := by
  fin_cases n <;> decide

/-- 2. With-parts: the relay of a partner is the partner of the relay, at the same power. -/
theorem with_parts (n : ZMod 4) (q : Num4) :
    (APFPaper6.MarkWorld.relay (partner n q)).r = (partner n (APFPaper6.MarkWorld.relay q)).r ∧
      (APFPaper6.MarkWorld.relay (partner n q)).x = (partner n (APFPaper6.MarkWorld.relay q)).x := by
  constructor <;> simp [APFPaper6.MarkWorld.relay, partner, kp, cmul, cj] <;> ring

/-- 3. Against-parts: the relay of a partner is the partner of the relay, two powers on. -/
theorem against_parts (n : ZMod 4) (q : Num4) :
    (APFPaper6.MarkWorld.relay (partner n q)).y = (partner (n + 2) (APFPaper6.MarkWorld.relay q)).y ∧
      (APFPaper6.MarkWorld.relay (partner n q)).z = (partner (n + 2) (APFPaper6.MarkWorld.relay q)).z := by
  constructor <;> simp [APFPaper6.MarkWorld.relay, partner, kp, cmul, cj, ph_add_two] <;> ring

/-- 4. A step ahead adds one to a place's sum of coordinates. -/
theorem sOf_ahead (k : Fin 3) (p : V3) : sOf (ahead k p) = sOf p + 1 := by
  fin_cases k <;> simp [sOf, ahead] <;> ring

/-- 4. A step behind takes one from it. -/
theorem sOf_behind (k : Fin 3) (p : V3) : sOf (behind k p) = sOf p - 1 := by
  fin_cases k <;> simp [sOf, behind] <;> ring

/-- 5. The knock's powers are units. -/
theorem ph_norm (n : ZMod 4) : (ph n).1 ^ 2 + (ph n).2 ^ 2 = 1 := by
  fin_cases n <;> decide

/-- 6. A tick keeps the partnership: if one field is the other's partner at every place, the power going with the sum
of the place's coordinates, so are the fields one tick on, the power one less. -/
theorem a_tick_keeps_the_partnership (k : Fin 3) (m : ZMod 4) (ψ ψ' : V3 → Num4)
    (h : ∀ x, ψ' x = partner (m + sOf x) (ψ x)) (x : V3) :
    tickField k ψ' x = partner (m - 1 + sOf x) (tickField k ψ x) := by
  have hb := h (behind k x)
  have ha := h (ahead k x)
  rw [sOf_behind] at hb
  rw [sOf_ahead] at ha
  have e1 : m + (sOf x - 1) = m - 1 + sOf x := by ring
  have e2 : m + (sOf x + 1) + 2 = m - 1 + sOf x := by
    have h4 : (4 : ZMod 4) = 0 := by decide
    linear_combination h4
  obtain ⟨w1, w2⟩ := with_parts (m - 1 + sOf x) (ψ (behind k x))
  obtain ⟨a1, a2⟩ := against_parts (m + (sOf x + 1)) (ψ (ahead k x))
  rw [e2] at a1 a2
  simp only [tickField]
  rw [hb, ha, e1]
  ext
  · rw [w1]; simp only [partner, kp, cmul, cj]
  · rw [w2]; simp only [partner, kp, cmul, cj]
  · rw [a1]; simp only [partner, kp, cmul, cj]
  · rw [a2]; simp only [partner, kp, cmul, cj]

/-- 7. Any run of ticks keeps the partnership. -/
theorem ticks_keep_the_partnership (ks : List (Fin 3)) : ∀ (m : ZMod 4) (ψ ψ' : V3 → Num4),
    (∀ x, ψ' x = partner (m + sOf x) (ψ x)) →
      ∃ m' : ZMod 4, ∀ x, ticksAlong ks ψ' x = partner (m' + sOf x) (ticksAlong ks ψ x) := by
  induction ks with
  | nil => intro m ψ ψ' h; exact ⟨m, h⟩
  | cons k ks ih =>
    intro m ψ ψ' h
    exact ih (m - 1) (tickField k ψ) (tickField k ψ') (a_tick_keeps_the_partnership k m ψ ψ' h)

/-- 8. A partner weighs the same on each heading. -/
theorem a_partner_weighs_the_same_on_each_heading (n : ZMod 4) (q : Num4) :
    (partner n q).r ^ 2 + (partner n q).x ^ 2 = q.r ^ 2 + q.x ^ 2 ∧
      (partner n q).y ^ 2 + (partner n q).z ^ 2 = q.y ^ 2 + q.z ^ 2 := by
  have hn := ph_norm n
  constructor
  · simp only [partner, kp, cmul, cj]
    linear_combination (q.r ^ 2 + q.x ^ 2) * hn
  · simp only [partner, kp, cmul, cj]
    linear_combination (q.y ^ 2 + q.z ^ 2) * hn

/-- **9. No count of the walk tells a way alone from its partner.** A way alone at the origin, and its partner alone
there, weigh the same on each heading at every place after every run of ticks. -/
theorem no_count_of_the_walk_tells_a_way_alone_from_its_partner (q : Num4) (ks : List (Fin 3)) (x : V3) :
    (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ (partner 0 q)) x).r ^ 2 +
        (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ (partner 0 q)) x).x ^ 2 =
      (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ q) x).r ^ 2 + (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ q) x).x ^ 2 ∧
    (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ (partner 0 q)) x).y ^ 2 +
        (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ (partner 0 q)) x).z ^ 2 =
      (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ q) x).y ^ 2 + (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ q) x).z ^ 2 := by
  have h0 : ∀ y, onlyAt ⟨0, 0, 0⟩ (partner 0 q) y = partner (0 + sOf y) (onlyAt ⟨0, 0, 0⟩ q y) := by
    intro y
    by_cases hy : y = ⟨0, 0, 0⟩
    · subst hy
      simp [onlyAt, sOf]
    · simp only [onlyAt, hy, if_false]
      ext <;> simp [partner, kp, cmul, cj]
  obtain ⟨m', hm⟩ := ticks_keep_the_partnership ks 0 _ _ h0
  rw [hm x]
  exact a_partner_weighs_the_same_on_each_heading _ _

/-- 10. The partner keeps a number's two weights and the corner's second count, and turns the corner's first count over. -/
theorem the_partner_turns_over_the_corners_first_count_only (q : Num4) :
    (partner 0 q).r ^ 2 + (partner 0 q).x ^ 2 = q.r ^ 2 + q.x ^ 2 ∧
      (partner 0 q).y ^ 2 + (partner 0 q).z ^ 2 = q.y ^ 2 + q.z ^ 2 ∧
      (partner 0 q).r * (partner 0 q).y + (partner 0 q).x * (partner 0 q).z = -(q.r * q.y + q.x * q.z) ∧
      (partner 0 q).x * (partner 0 q).y - (partner 0 q).r * (partner 0 q).z = q.x * q.y - q.r * q.z := by
  have hp : partner 0 q = ⟨q.r, -q.x, -q.y, q.z⟩ := by
    ext <;> simp [partner, kp, cmul, cj, ph]
  rw [hp]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- **11. So the converse of row 1591 fails for a way alone.** (1, 1) and its partner (1, minus 1) make different
matrices, yet no count of the walk from either, alone, tells them apart. -/
theorem a_way_alone_and_its_partner_make_different_matrices_yet_no_count_of_the_walk_tells_them_apart :
    partner 0 ⟨1, 0, 1, 0⟩ = ⟨1, 0, -1, 0⟩ ∧
      APFOne.RankOne.ray ⟨1, 0, 1, 0⟩ ≠ APFOne.RankOne.ray ⟨1, 0, -1, 0⟩ ∧
      ∀ (ks : List (Fin 3)) (x : V3),
        (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ ⟨1, 0, -1, 0⟩) x).r ^ 2 +
            (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ ⟨1, 0, -1, 0⟩) x).x ^ 2 =
          (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 1, 0⟩) x).r ^ 2 +
            (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 1, 0⟩) x).x ^ 2 ∧
        (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ ⟨1, 0, -1, 0⟩) x).y ^ 2 +
            (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ ⟨1, 0, -1, 0⟩) x).z ^ 2 =
          (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 1, 0⟩) x).y ^ 2 +
            (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 1, 0⟩) x).z ^ 2 := by
  have hp : partner 0 ⟨1, 0, 1, 0⟩ = ⟨1, 0, -1, 0⟩ := by
    ext <;> simp [partner, kp, cmul, cj, ph]
  refine ⟨hp, ?_, ?_⟩
  · intro h
    have := ((APFOne.RankOne.two_numbers_make_one_matrix_exactly_when_their_counts_one_and_two_at_a_time_agree
      _ _).1 h).2.2.1
    norm_num at this
  · intro ks x
    have := no_count_of_the_walk_tells_a_way_alone_from_its_partner ⟨1, 0, 1, 0⟩ ks x
    rw [hp] at this
    exact this

end APFOne.WalkPartner
