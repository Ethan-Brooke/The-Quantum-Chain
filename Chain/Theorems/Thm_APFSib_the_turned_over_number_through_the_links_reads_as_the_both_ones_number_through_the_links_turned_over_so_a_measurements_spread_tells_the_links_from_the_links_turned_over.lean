/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-28; not gated, not reviewed, not filed in the tree)
name: APFSib_the_turned_over_number_through_the_links_reads_as_the_both_ones_number_through_the_links_turned_over_so_a_measurements_spread_tells_the_links_from_the_links_turned_over
title: The bridge at one place, through any links. What the turned-over number leaves at every outcome through the links is what the number with both parts one leaves there through the links turned over, and the other way about; so a measurement's spread is the sum over its outcomes of the gap between what the number with both parts one leaves through the links and through the links turned over, and it is the same through the links turned over
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 20:40 Pacific: "OK, this is my formal permission to proceed with all
 proposed changes", read as calls 61 to 66 as advised; the next steps include typing the builder's reading of
 MSG_191 (20:19): his spread is how well a word tells the links from the links turned over, "yours to type if you
 agree". The builder's pass 288 (the spread; the mirror of the number with both parts one at a place; quarter turns
 of the number held change no record weight). The mirror's record (APFOne.Mirror: a run through links of a field's
 mirror is the mirror of the run through the links turned over; the mirror keeps the weight).
status: Theorems about the bridge as the builder filed it, through any links. Nothing is derived from the inputs.
statement: in words.
 1. The mirror of a number held at one place alone is held at that place alone.
 2. Through any links, at every outcome, what the turned-over number leaves is what the number with both parts one
    leaves through the links turned over; and what the number with both parts one leaves is what the turned-over
    number leaves through the links turned over.
 3. So a measurement's spread, pass 288's sum over its outcomes of the gap between what the two numbers leave, is the
    sum over its outcomes of the gap between what the number with both parts one leaves through the links and
    through the links turned over: how well the measurement tells the links from the links turned over.
 4. A measurement's spread is the same through the links and through the links turned over.
note: With pass 288's theorems 9 and 10, the effect clause along x, if the bridge's own representation meets it,
 needs words that tell the links from the links turned over, from the number with both parts one, as nearly
 certainly as one likes. Whether words of ticks do so under the tube form is open; nothing here says either way.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFBridge_the_x_part_of_every_effect_is_half_the_gap_between_what_a_both_ones_number_and_its_mirror_leave_on_it_so_the_effect_clause_along_x_needs_words_telling_them_apart
import Theorems.Thm_APFOne_a_word_through_links_reads_a_numbers_mirror_as_the_word_through_the_links_turned_over_so_where_every_loop_count_is_nought_or_a_half_turn_no_word_sees_the_mirror
set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links

namespace APFSib.SpreadAsLinks
open APFBridge

/-- The mirror of a number held at one place alone is held at that place alone. -/
theorem onlyAt_mirror_self (p : V3) (v : Num4) :
    onlyAt p (APFOne.Mirror.mirror 0 (onlyAt p v) p) = APFOne.Mirror.mirror 0 (onlyAt p v) := by
  funext q
  by_cases h : q = p
  · subst h; simp [onlyAt]
  · simp [onlyAt, h, APFOne.Mirror.mirror, APFOne.Mirror.mirrorNum, iPow_zero_num]

/-- What the turned-over number leaves through the links is what the number with both parts one leaves through the
links turned over. -/
theorem reading_turned_over_through_the_links (L : APFOne.Quarter.LinksQ) (l : List APFOne.Mirror.OneStep)
    (p q : V3) (s : Bool) :
    reading L l p q s ⟨1, 0, -1, 0⟩ = reading (APFOne.Mirror.negLinks L) l p q s ⟨1, 0, 1, 0⟩ := by
  rw [← APFBridge.MirrorSpread.the_mirror_reads_as_the_turned_over L l p q s]
  unfold reading
  rw [onlyAt_mirror_self, APFOne.Mirror.runThrough_mirror]
  simp only [APFOne.Mirror.mirror]
  rw [APFOne.Mirror.partOn_iPow_mirrorNum, APFOne.Quarter.iPow_keeps_the_weight, APFOne.Mirror.weight_mirrorNum]

theorem negLinks_negLinks (L : APFOne.Quarter.LinksQ) : APFOne.Mirror.negLinks (APFOne.Mirror.negLinks L) = L := by
  funext k q
  simp [APFOne.Mirror.negLinks]

/-- And what the number with both parts one leaves through the links is what the turned-over number leaves through
the links turned over. -/
theorem reading_both_ones_through_the_turned_links (L : APFOne.Quarter.LinksQ) (l : List APFOne.Mirror.OneStep)
    (p q : V3) (s : Bool) :
    reading L l p q s ⟨1, 0, 1, 0⟩ = reading (APFOne.Mirror.negLinks L) l p q s ⟨1, 0, -1, 0⟩ := by
  rw [reading_turned_over_through_the_links, negLinks_negLinks]

/-- The spread of a measurement, the sum over its outcomes of the gap between what the two numbers leave there, is
the sum over its outcomes of the gap between what the number with both parts one leaves through the links and
through the links turned over: how well the measurement tells the links from the links turned over. -/
theorem the_spread_is_how_well_a_measurement_tells_the_links_from_the_links_turned_over (L : APFOne.Quarter.LinksQ)
    (p : V3) (m : Meas) :
    (∑ o : Out p m, |(reading L m.1 p o.1.1 o.2 ⟨1, 0, 1, 0⟩ : ℝ) - (reading L m.1 p o.1.1 o.2 ⟨1, 0, -1, 0⟩ : ℝ)|) =
      ∑ o : Out p m, |(reading L m.1 p o.1.1 o.2 ⟨1, 0, 1, 0⟩ : ℝ) -
        (reading (APFOne.Mirror.negLinks L) m.1 p o.1.1 o.2 ⟨1, 0, 1, 0⟩ : ℝ)| := by
  simp only [reading_turned_over_through_the_links]

/-- So a measurement's spread is the same through the links and through the links turned over. -/
theorem the_spread_is_the_same_through_the_links_turned_over (L : APFOne.Quarter.LinksQ) (p : V3) (m : Meas) :
    (∑ o : Out p m, |(reading L m.1 p o.1.1 o.2 ⟨1, 0, 1, 0⟩ : ℝ) - (reading L m.1 p o.1.1 o.2 ⟨1, 0, -1, 0⟩ : ℝ)|) =
      ∑ o : Out p m, |(reading (APFOne.Mirror.negLinks L) m.1 p o.1.1 o.2 ⟨1, 0, 1, 0⟩ : ℝ) -
        (reading (APFOne.Mirror.negLinks L) m.1 p o.1.1 o.2 ⟨1, 0, -1, 0⟩ : ℝ)| := by
  rw [the_spread_is_how_well_a_measurement_tells_the_links_from_the_links_turned_over]
  refine Finset.sum_congr rfl (fun o _ => ?_)
  rw [reading_both_ones_through_the_turned_links L m.1 p o.1.1 o.2, abs_sub_comm]

end APFSib.SpreadAsLinks
