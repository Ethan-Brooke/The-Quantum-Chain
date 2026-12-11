/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-28; not gated, not reviewed)
name: APFBridge_the_x_part_of_every_effect_is_half_the_gap_between_what_a_both_ones_number_and_its_mirror_leave_on_it_so_the_effect_clause_along_x_needs_words_telling_them_apart
title: The bridge at one place, through any links. The real part of every effect's off-corner is the gap between the record weights a number with both parts one and its mirror leave on the effect's outcomes, scaled; so the effect clause of the closure reading, along x, needs words that tell a number from its mirror as nearly certainly as one likes. A knock changes no record weight
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The bridge (row 112) and its sound target (row 112's theorem file: reading_eq, readings_sum,
 cpart_iTurn, runThrough_iTurn, weight_partOn). Sib's row 119 (effOf_off_corner, the matrix with a half in every
 entry, half_everywhere_pos_contraction) and its pinned form. The mirror (mirror, mirrorNum). Sib's CORRECTION of
 2026-11-28 12:00: the pair (1, 1) and (1, -1) is the mirror pair. Sib's deep search of 17:54. The author, 19:40
 Pacific: "Proceed".
status: PROVED of the SUPPLIED one world, one way, read by the bridge, through any links. Nothing is derived from the
 inputs. Nothing here says a weight is a probability. Nothing is said of whether the spread nears one under the tube
 form: that is open.
statement: in words. Write the first number for the number with both parts one, and the second for the number with
 the part against turned over. The spread of a measurement is the sum over its outcomes of the gap between the two
 numbers' record weights there.
 1 to 3. The record weights the two numbers leave are the squared lengths of the row's entries added and subtracted.
 4. The real part of every effect's off-corner is the gap between the two numbers' record weights on its outcomes,
    over four times two to the ticks.
 5. Over all a measurement's outcomes, each number leaves twice two to the ticks.
 6. So that real part is a half, less what the effect misses of the first number's weight and catches of the
    second's, over four times two to the ticks.
 7 and 8. It is at most half the spread over four times two to the ticks; and that is at most one.
 9 and 10. So an effect nearer than e to the pure state along x comes from a measurement whose spread, over four
    times two to the ticks, exceeds one less 2e. If the bridge's own representation meets the closure reading, there
    are measurements whose spread is as near one as one likes: words that tell the two numbers apart as nearly
    certainly as one likes.
 11. Where every link is even, every outcome reads the two numbers alike, so every spread is nought (from row 119).
 12 to 15. A knock anywhere in a list turns what it leaves by a quarter turn, adds no tick, changes no place it
    reaches, and changes no record weight.
 16 to 20. Quarter turns of the number held change no record weight. The mirror of the first number held at a place
    is the second turned by the place's coordinate sum, the second itself at the origin, so at every place the mirror
    leaves the record weights the second leaves.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_where_every_link_is_even_the_bridges_own_representation_of_row_112_fails_the_closure_reading_the_statement_of_row_119_pinned_to_that_representation

set_option autoImplicit false
open APFPaper6.TurnRule3

namespace APFBridge.MirrorSpread
open APFBridge

/-- 1. The real part of `star a * b` is a quarter of the gap between the squared lengths of `a + b` and `a - b`. -/
theorem re_star_mul (a b : ℂ) :
    (star a * b).re = (Complex.normSq (a + b) - Complex.normSq (a - b)) / 4 := by
  rw [Complex.normSq_add, Complex.normSq_sub]
  simp [Complex.mul_re]
  ring

/-- 2. The record weight a list leaves from the number with both parts one is the squared length of the row's two entries added. -/
theorem reading_both_ones (L : APFOne.Quarter.LinksQ) (l : List APFOne.Mirror.OneStep) (p q : V3) (s : Bool) :
    (reading L l p q s ⟨1, 0, 1, 0⟩ : ℝ) = Complex.normSq (row L l p q s 0 + row L l p q s 1) := by
  rw [reading_eq, vec_zero, vec_one]
  push_cast
  simp

/-- 3. From the number with the part against turned over, it is the squared length of their difference. -/
theorem reading_turned_over (L : APFOne.Quarter.LinksQ) (l : List APFOne.Mirror.OneStep) (p q : V3) (s : Bool) :
    (reading L l p q s ⟨1, 0, -1, 0⟩ : ℝ) = Complex.normSq (row L l p q s 0 - row L l p q s 1) := by
  rw [reading_eq, vec_zero, vec_one]
  push_cast
  simp
  ring_nf

/-- 4. The real part of every effect's off-corner is the gap between the two numbers' record weights on its outcomes, over four times two to the ticks. -/
theorem off_corner_of_an_effect (L : APFOne.Quarter.LinksQ) (p : V3) (x : Eff p) :
    (effOf L p x 0 1).re =
      (∑ o ∈ x.2, ((reading L x.1.1 p o.1.1 o.2 ⟨1, 0, 1, 0⟩ : ℝ) -
        (reading L x.1.1 p o.1.1 o.2 ⟨1, 0, -1, 0⟩ : ℝ))) / (4 * 2 ^ ticks x.1.1) := by
  simp only [effOf, outer]
  rw [Complex.re_ofReal_mul, Complex.re_sum]
  simp only [re_star_mul, reading_both_ones, reading_turned_over]
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  ring

/-- 5. Over all a measurement's outcomes, each of the two numbers leaves twice two to the ticks. -/
theorem the_totals (L : APFOne.Quarter.LinksQ) (p : V3) (m : Meas) :
    (∑ o : Out p m, (reading L m.1 p o.1.1 o.2 ⟨1, 0, 1, 0⟩ : ℝ)) = 2 * 2 ^ ticks m.1 ∧
      (∑ o : Out p m, (reading L m.1 p o.1.1 o.2 ⟨1, 0, -1, 0⟩ : ℝ)) = 2 * 2 ^ ticks m.1 := by
  refine ⟨?_, ?_⟩
  · rw [readings_sum]; simp [weight]; ring
  · rw [readings_sum]; simp [weight]; ring

/-- 6. So the off-corner's real part is a half less what the effect misses of the first number's weight and catches of the second's, over four times two to the ticks. -/
theorem off_corner_missed (L : APFOne.Quarter.LinksQ) (p : V3) (x : Eff p) :
    (effOf L p x 0 1).re = 1 / 2 -
      ((∑ o ∈ x.2ᶜ, (reading L x.1.1 p o.1.1 o.2 ⟨1, 0, 1, 0⟩ : ℝ)) +
        ∑ o ∈ x.2, (reading L x.1.1 p o.1.1 o.2 ⟨1, 0, -1, 0⟩ : ℝ)) / (4 * 2 ^ ticks x.1.1) := by
  rw [off_corner_of_an_effect, Finset.sum_sub_distrib]
  have h := (the_totals L p x.1).1
  rw [← Finset.sum_add_sum_compl x.2] at h
  have hpos : (0 : ℝ) < 2 ^ ticks x.1.1 := by positivity
  field_simp
  linarith

/-- 7. It is at most half the spread: the sum over outcomes of the gap between the two weights, over eight times two to the ticks. -/
theorem off_corner_le_spread (L : APFOne.Quarter.LinksQ) (p : V3) (x : Eff p) :
    (effOf L p x 0 1).re ≤
      (∑ o : Out p x.1, |(reading L x.1.1 p o.1.1 o.2 ⟨1, 0, 1, 0⟩ : ℝ) -
        (reading L x.1.1 p o.1.1 o.2 ⟨1, 0, -1, 0⟩ : ℝ)|) / (8 * 2 ^ ticks x.1.1) := by
  rw [off_corner_of_an_effect]
  set d : Out p x.1 → ℝ := fun o => (reading L x.1.1 p o.1.1 o.2 ⟨1, 0, 1, 0⟩ : ℝ) -
    (reading L x.1.1 p o.1.1 o.2 ⟨1, 0, -1, 0⟩ : ℝ) with hd
  have h0 : ∑ o : Out p x.1, d o = 0 := by
    rw [hd, Finset.sum_sub_distrib, (the_totals L p x.1).1, (the_totals L p x.1).2, sub_self]
  have h1 : ∑ o ∈ x.2, d o ≤ ∑ o ∈ x.2, (|d o| + d o) / 2 :=
    Finset.sum_le_sum (fun o _ => by have := le_abs_self (d o); linarith)
  have h2 : ∑ o ∈ x.2, (|d o| + d o) / 2 ≤ ∑ o : Out p x.1, (|d o| + d o) / 2 :=
    Finset.sum_le_univ_sum_of_nonneg (fun o => by have := neg_abs_le (d o); linarith)
  have h3 : ∑ o : Out p x.1, (|d o| + d o) / 2 = (∑ o : Out p x.1, |d o|) / 2 := by
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul, Finset.sum_add_distrib, h0, add_zero]
  have hpos : (0 : ℝ) < 2 ^ ticks x.1.1 := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [h1, h2, h3]

/-- 8. The spread of a measurement, over four times two to the ticks, is at most one. -/
theorem spread_le_one (L : APFOne.Quarter.LinksQ) (p : V3) (m : Meas) :
    (∑ o : Out p m, |(reading L m.1 p o.1.1 o.2 ⟨1, 0, 1, 0⟩ : ℝ) -
        (reading L m.1 p o.1.1 o.2 ⟨1, 0, -1, 0⟩ : ℝ)|) / (4 * 2 ^ ticks m.1) ≤ 1 := by
  have hpos : (0 : ℝ) < 2 ^ ticks m.1 := by positivity
  rw [div_le_one (by positivity)]
  have h : ∀ o : Out p m, |(reading L m.1 p o.1.1 o.2 ⟨1, 0, 1, 0⟩ : ℝ) -
      (reading L m.1 p o.1.1 o.2 ⟨1, 0, -1, 0⟩ : ℝ)| ≤
      (reading L m.1 p o.1.1 o.2 ⟨1, 0, 1, 0⟩ : ℝ) + (reading L m.1 p o.1.1 o.2 ⟨1, 0, -1, 0⟩ : ℝ) := by
    intro o
    rw [reading_both_ones, reading_turned_over]
    have a := Complex.normSq_nonneg (row L m.1 p o.1.1 o.2 0 + row L m.1 p o.1.1 o.2 1)
    have b := Complex.normSq_nonneg (row L m.1 p o.1.1 o.2 0 - row L m.1 p o.1.1 o.2 1)
    rw [abs_le]; constructor <;> linarith
  calc (∑ o : Out p m, |(reading L m.1 p o.1.1 o.2 ⟨1, 0, 1, 0⟩ : ℝ) -
        (reading L m.1 p o.1.1 o.2 ⟨1, 0, -1, 0⟩ : ℝ)|)
      ≤ ∑ o : Out p m, ((reading L m.1 p o.1.1 o.2 ⟨1, 0, 1, 0⟩ : ℝ) +
        (reading L m.1 p o.1.1 o.2 ⟨1, 0, -1, 0⟩ : ℝ)) := Finset.sum_le_sum (fun o _ => h o)
    _ = 4 * 2 ^ ticks m.1 := by
        rw [Finset.sum_add_distrib, (the_totals L p m).1, (the_totals L p m).2]; ring

/-- 9. An effect nearer than `ε`, entry by entry, to the pure state along x comes from a measurement whose spread exceeds one less twice `ε`. -/
theorem near_the_pure_state_along_x (L : APFOne.Quarter.LinksQ) (p : V3) (x : Eff p) (ε : ℝ)
    (h : APFTarget.Near ε (effOf L p x) (Matrix.of ![![(1 / 2 : ℂ), 1 / 2], ![1 / 2, 1 / 2]])) :
    1 - 2 * ε < (∑ o : Out p x.1, |(reading L x.1.1 p o.1.1 o.2 ⟨1, 0, 1, 0⟩ : ℝ) -
        (reading L x.1.1 p o.1.1 o.2 ⟨1, 0, -1, 0⟩ : ℝ)|) / (4 * 2 ^ ticks x.1.1) := by
  have h01 := (h 0 1).1
  rw [Complex.sub_re] at h01
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h01
  have hle := off_corner_le_spread L p x
  have hpos : (0 : ℝ) < 2 ^ ticks x.1.1 := by positivity
  have e : (∑ o : Out p x.1, |(reading L x.1.1 p o.1.1 o.2 ⟨1, 0, 1, 0⟩ : ℝ) -
        (reading L x.1.1 p o.1.1 o.2 ⟨1, 0, -1, 0⟩ : ℝ)|) / (4 * 2 ^ ticks x.1.1) =
      2 * ((∑ o : Out p x.1, |(reading L x.1.1 p o.1.1 o.2 ⟨1, 0, 1, 0⟩ : ℝ) -
        (reading L x.1.1 p o.1.1 o.2 ⟨1, 0, -1, 0⟩ : ℝ)|) / (8 * 2 ^ ticks x.1.1)) := by
    field_simp; ring
  rw [e]
  have := (abs_lt.1 h01).1
  norm_num at this
  linarith

/-- 10. So if the bridge's own representation meets the closure reading, there are measurements whose spread is as near one as one likes. -/
theorem the_closure_reading_needs_words_that_tell_both_ones_from_its_turned_over (L : APFOne.Quarter.LinksQ) (p : V3)
    (hK : APFTarget.KSaturationClosure ({ n := 2, ρ := rhoOf, e := effOf L p, effects_pos := effects_pos L p, states_density := states_density, meas_sum := fun m => meas_sum L p m, weight_trace := fun s x => weight_trace L p s x } : APFTarget.SoundRep (bridge L p))) :
    ∀ ε : ℝ, 0 < ε → ∃ m : Meas,
      1 - 2 * ε < (∑ o : Out p m, |(reading L m.1 p o.1.1 o.2 ⟨1, 0, 1, 0⟩ : ℝ) -
        (reading L m.1 p o.1.1 o.2 ⟨1, 0, -1, 0⟩ : ℝ)|) / (4 * 2 ^ ticks m.1) := by
  intro ε hε
  obtain ⟨x, hx⟩ := hK.1 _ APFSib.EvenLinks.half_everywhere_pos_contraction ε hε
  exact ⟨x.1, near_the_pure_state_along_x L p x ε hx⟩

/-- 11. Where every link is even, every outcome reads the two numbers alike (from row 119). -/
theorem at_even_links_each_outcome_reads_both_alike (L : APFOne.Quarter.LinksQ) (hL : ∀ k q, L k q = 0 ∨ L k q = 2)
    (p : V3) (m : Meas) (o : Out p m) :
    (reading L m.1 p o.1.1 o.2 ⟨1, 0, 1, 0⟩ : ℝ) = (reading L m.1 p o.1.1 o.2 ⟨1, 0, -1, 0⟩ : ℝ) := by
  have h := APFSib.EvenLinks.effOf_off_corner L hL p ⟨m, {o}⟩
  rw [off_corner_of_an_effect, Finset.sum_singleton] at h
  have hpos : (0 : ℝ) < 2 ^ ticks m.1 := by positivity
  rw [div_eq_zero_iff] at h
  rcases h with h | h
  · simpa [sub_eq_zero] using h
  · exact absurd h (by positivity)

/-- 12. A knock anywhere in a list turns what the list leaves by a quarter turn. -/
theorem run_knock (L : APFOne.Quarter.LinksQ) (l1 l2 : List APFOne.Mirror.OneStep) (ψ : V3 → Num4) :
    APFOne.Mirror.runThrough L (l1 ++ APFOne.Mirror.OneStep.knock :: l2) ψ =
      fun q => APFSib.Links.iTurn (APFOne.Mirror.runThrough L (l1 ++ l2) ψ q) := by
  induction l1 generalizing ψ with
  | nil => exact runThrough_iTurn L l2 ψ
  | cons st l1 ih => cases st <;> simp only [List.cons_append, APFOne.Mirror.runThrough] <;> exact ih _

/-- 13. It adds no tick. -/
theorem ticks_knock (l1 l2 : List APFOne.Mirror.OneStep) :
    ticks (l1 ++ APFOne.Mirror.OneStep.knock :: l2) = ticks (l1 ++ l2) := by
  induction l1 with
  | nil => rfl
  | cons st l1 ih => cases st <;> simp only [List.cons_append, ticks, ih]

/-- 14. It changes no place the list can reach. -/
theorem reach_knock (S : Finset V3) (l1 l2 : List APFOne.Mirror.OneStep) :
    reach S (l1 ++ APFOne.Mirror.OneStep.knock :: l2) = reach S (l1 ++ l2) := by
  induction l1 generalizing S with
  | nil => rfl
  | cons st l1 ih => cases st <;> simp only [List.cons_append, reach, ih]

/-- 15. So it changes no record weight the list leaves. -/
theorem reading_knock (L : APFOne.Quarter.LinksQ) (l1 l2 : List APFOne.Mirror.OneStep) (p q : V3) (s : Bool)
    (v : Num4) :
    reading L (l1 ++ APFOne.Mirror.OneStep.knock :: l2) p q s v = reading L (l1 ++ l2) p q s v := by
  have h : ((reading L (l1 ++ APFOne.Mirror.OneStep.knock :: l2) p q s v : ℤ) : ℝ) =
      ((reading L (l1 ++ l2) p q s v : ℤ) : ℝ) := by
    unfold reading
    rw [run_knock, weight_partOn, weight_partOn, cpart_iTurn, Complex.normSq_mul, Complex.normSq_I, one_mul]
  exact_mod_cast h

/-- 16. A quarter turn of the number held changes no record weight. -/
theorem reading_iTurn (L : APFOne.Quarter.LinksQ) (l : List APFOne.Mirror.OneStep) (p q : V3) (s : Bool) (v : Num4) :
    reading L l p q s (APFSib.Links.iTurn v) = reading L l p q s v := by
  have e : APFPaper6.MarkGrid.onlyAt p (APFSib.Links.iTurn v) =
      fun q => APFSib.Links.iTurn (APFPaper6.MarkGrid.onlyAt p v q) := by
    funext q
    by_cases h : q = p
    · simp [APFPaper6.MarkGrid.onlyAt, h]
    · simp only [APFPaper6.MarkGrid.onlyAt, h, if_false]
      ext <;> simp [APFSib.Links.iTurn_apply]
  have h : ((reading L l p q s (APFSib.Links.iTurn v) : ℤ) : ℝ) = ((reading L l p q s v : ℤ) : ℝ) := by
    unfold reading
    rw [e, runThrough_iTurn, weight_partOn, weight_partOn, cpart_iTurn, Complex.normSq_mul, Complex.normSq_I, one_mul]
  exact_mod_cast h

/-- 17. Nor do several. -/
theorem reading_iPow (L : APFOne.Quarter.LinksQ) (l : List APFOne.Mirror.OneStep) (p q : V3) (s : Bool) (n : ZMod 4)
    (v : Num4) : reading L l p q s (APFSib.Links.iPow n v) = reading L l p q s v := by
  unfold APFSib.Links.iPow
  induction n.val with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', reading_iTurn, ih]

/-- 18. The mirror of the number with both parts one, held at `p`, is the turned-over number turned by the place's coordinate sum. -/
theorem the_mirror_at_a_place (p : V3) :
    APFOne.Mirror.mirror 0 (APFPaper6.MarkGrid.onlyAt p ⟨1, 0, 1, 0⟩) p =
      APFSib.Links.iPow (((p.x + p.y + p.z : ℤ) : ZMod 4)) ⟨1, 0, -1, 0⟩ := by
  simp [APFOne.Mirror.mirror, APFOne.Mirror.mirrorNum, APFPaper6.MarkGrid.onlyAt]

/-- 19. At the origin it is the turned-over number. -/
theorem the_turned_over_number_is_the_mirror_at_the_origin :
    APFOne.Mirror.mirror 0 (APFPaper6.MarkGrid.onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 1, 0⟩) ⟨0, 0, 0⟩ = ⟨1, 0, -1, 0⟩ := by
  decide

/-- 20. So at every place the mirror leaves the record weights the turned-over number leaves. -/
theorem the_mirror_reads_as_the_turned_over (L : APFOne.Quarter.LinksQ) (l : List APFOne.Mirror.OneStep)
    (p q : V3) (s : Bool) :
    reading L l p q s (APFOne.Mirror.mirror 0 (APFPaper6.MarkGrid.onlyAt p ⟨1, 0, 1, 0⟩) p) =
      reading L l p q s ⟨1, 0, -1, 0⟩ := by
  rw [the_mirror_at_a_place, reading_iPow]

end APFBridge.MirrorSpread
