/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-05; not gated, not reviewed)
name: APFPaper5_the_side_of_a_loops_turn_derived_from_gauge_a_knock_done_place_by_place_is_carried_only_by_links_on_the_knocks_side_so_loop_turns_are_phases_seen_only_where_runs_meet
title: The side of a loop's turn, derived from gauge. A knock done place by place is carried only by links on the
 knock's side, so loop turns are phases, seen only where runs meet
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05: 21:12, "Could it be both - diff readings of same
 thing"; 21:17, "No need for a call - let's derive this. Use physics as your guide- see gauge and quantum form".
 Directions; not rulings. Row 439 (the join to the far end): the knock is the carrier's i; near-side numbers are
 phases, far-side numbers turn the carrier; the far end's readings see the far side and not the near. Sib's row
 423: knocking a ring is a naming, and the field's end holds with each place knocked its own number of times.
 Her row 424: on the supplied grid, turned links carry it. Her row 440: in the mended world of marks the links
 go round with each hop's number from the near side. The mirror of the last part: Sib's file of 17:26 (row
 430), the hand.
status: PROVED. No definition is added. Said of the grid's numbers and product, the turn in place, and the
 bridge's reading `ket`.
statement: in words.
 1. The mirror of the last part reverses every product.
 2. So it carries a near-side product by a number on one heading to the far-side product by that number, and
    the knock with it: near and far, alone, are a naming.
 3. Gauge from the knock's side: where the numbers at each place are renamed by numbers with a two-sided
    reverse, a near-side link that carries a field carries the renamed field, as the link renamed at its ends.
 4. Gauge from the other side: one knock of difference between a link's two ends is carried by no far-side
    link, unless the link is nought.
 5. On one heading, a loop's number is unchanged by renaming at its place.
 6. The quantum form: where two runs meet, the far end's reading of their turns added is the squared size of
    the sum times the reading of the vector; for two points of the circle that size is two and twice the real
    part of the one against the other.
 7. So the relative turn is seen: two runs that agree weigh twice what two runs a quarter turn apart weigh.
 8. So the side is derived, against the knock: a knock of difference is carried by a link from the knock's
    side, and by none from the other side.
note: What it shows. Which side, alone, is a naming (1, 2): the mirror moves the knock and a loop's turn together.
 What is not a naming is the side against the knock. On the gauge principle, that a knock done place by place is
 a renaming the links carry (Sib's rows 423 and 424), the links act from the knock's side (3, 4, 8). So a loop's
 turn acts from the knock's side. At a place it is a phase that the far end's readings do not see (row 439). It
 is unchanged by renaming (5). It is seen where two runs meet, by their relative turn (6, 7): the form of the
 Aharonov–Bohm effect, by hand. Sib's mended world of marks has its links on the near side, the knock's (row
 440). WHAT IT RESTS ON. The gauge principle as the guide: that the links must carry the knock done place by
 place. On the chain, row 423 shows that knocking place by place is unseen by the field's end; that links carry
 it is supplied on the grid (row 424), not derived. WHAT IT DOES NOT SHOW. That the gauge principle follows from
 the inputs. That a loop's turn is physically the electromagnetic phase. Born, the transfer, the carrier gap. No
 lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBridge_OneWayAtAPlaceAsPaper5sFragmentMixturesOfNumbersHeldThereAndWordsReadAtEveryPlaceAndSide
import Definitions.Def_APFPaper6_ATurnInPlace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace APFPaper5.TheSideOfALoopsTurn

open APFPaper6.TurnRule3 APFBridge Complex

/-- **1. The mirror of the last part reverses every product.** -/
theorem the_mirror_of_the_last_part_reverses_every_product (p q : Num4) :
    (⟨(qmul p q).r, (qmul p q).x, (qmul p q).y, -(qmul p q).z⟩ : Num4) =
      qmul ⟨q.r, q.x, q.y, -q.z⟩ ⟨p.r, p.x, p.y, -p.z⟩ := by
  simp only [qmul, Num4.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- **2. So it carries a near-side product by a number on one heading to the far-side product by the same
number, and the knock with it.** Near and far, alone, are a naming. -/
theorem the_mirror_carries_a_near_side_product_on_one_heading_to_the_far_side_and_the_knock_with_it
    (a b : ℤ) (q : Num4) :
    (⟨(qmul ⟨a, b, 0, 0⟩ q).r, (qmul ⟨a, b, 0, 0⟩ q).x, (qmul ⟨a, b, 0, 0⟩ q).y, -(qmul ⟨a, b, 0, 0⟩ q).z⟩ :
      Num4) = qmul ⟨q.r, q.x, q.y, -q.z⟩ ⟨a, b, 0, 0⟩ ∧
    (⟨(turnInPlace ⟨0, 1, 0, 0⟩ q).r, (turnInPlace ⟨0, 1, 0, 0⟩ q).x, (turnInPlace ⟨0, 1, 0, 0⟩ q).y,
      -(turnInPlace ⟨0, 1, 0, 0⟩ q).z⟩ : Num4) = qmul ⟨q.r, q.x, q.y, -q.z⟩ ⟨0, 1, 0, 0⟩ := by
  constructor <;> simp only [turnInPlace, qmul, Num4.mk.injEq] <;> refine ⟨by ring, by ring, by ring, by ring⟩

/-- **3. Gauge, from the knock's side.** Where numbers at each place are renamed by numbers with a two-sided
reverse, a link acting from the near side that carries a field carries the renamed field, as the link renamed at
its two ends. -/
theorem a_near_side_link_carries_every_renaming_place_by_place {P : Type*} (F : P → Num4) (g h : P → Num4)
    (hgh : ∀ x, qmul (g x) (h x) = ⟨1, 0, 0, 0⟩ ∧ qmul (h x) (g x) = ⟨1, 0, 0, 0⟩)
    (p q : P) (u : Num4) (hF : F q = qmul u (F p)) :
    qmul (g q) (F q) = qmul (qmul (g q) (qmul u (h p))) (qmul (g p) (F p)) := by
  have assoc : ∀ a b c : Num4, qmul (qmul a b) c = qmul a (qmul b c) := by
    intro a b c; simp only [qmul, Num4.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring⟩
  have one_mul' : ∀ a : Num4, qmul ⟨1, 0, 0, 0⟩ a = a := by
    rintro ⟨r, x, y, z⟩; simp only [qmul, Num4.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring⟩
  rw [hF, assoc, assoc, ← assoc (h p), (hgh p).2, one_mul']

/-- **4. Gauge, from the other side.** One knock of difference between the two ends of a link is carried by no
link acting from the far side, unless the link is nought. -/
theorem no_far_side_link_carries_one_knock_of_difference (u : Num4) (hu : u ≠ ⟨0, 0, 0, 0⟩) :
    ¬ ∃ u' : Num4, ∀ x : Num4, turnInPlace ⟨0, 1, 0, 0⟩ (qmul x u) = qmul x u' := by
  rintro ⟨u', h⟩
  have h1 := h ⟨1, 0, 0, 0⟩
  have h2 := h ⟨0, 0, 1, 0⟩
  obtain ⟨r, x, y, z⟩ := u
  obtain ⟨r', x', y', z'⟩ := u'
  simp only [turnInPlace, qmul, Num4.mk.injEq] at h1 h2
  apply hu
  simp only [Num4.mk.injEq]
  omega

/-- **5. On one heading, a loop's number is unchanged by renaming at its place.** -/
theorem on_one_heading_a_loops_number_is_unchanged_by_renaming_at_its_place (a b c d e f : ℤ)
    (hgh : qmul ⟨a, b, 0, 0⟩ ⟨e, f, 0, 0⟩ = ⟨1, 0, 0, 0⟩) :
    qmul ⟨a, b, 0, 0⟩ (qmul ⟨c, d, 0, 0⟩ ⟨e, f, 0, 0⟩) = ⟨c, d, 0, 0⟩ := by
  simp only [qmul, Num4.mk.injEq] at hgh ⊢
  obtain ⟨h1, h2, -, -⟩ := hgh
  refine ⟨?_, ?_, by ring, by ring⟩
  · linear_combination c * h1 - d * h2
  · linear_combination d * h1 + c * h2

/-- **6. The quantum form: where two runs meet, the far end's reading sees their relative turn.** The reading of
the two runs' turns added, on any vector, is the squared size of the sum times the reading of the vector; for two
points of the circle that size is two and twice the real part of the one against the other. -/
theorem where_two_runs_meet_the_far_ends_reading_sees_their_relative_turn (t₁ t₂ : ℂ) (v : Fin 2 → ℂ) :
    ket ((t₁ + t₂) • v) = ((Complex.normSq (t₁ + t₂) : ℝ) : ℂ) • ket v ∧
      (‖t₁‖ = 1 → ‖t₂‖ = 1 → Complex.normSq (t₁ + t₂) = 2 + 2 * (t₁ * (starRingEnd ℂ) t₂).re) := by
  refine ⟨?_, fun h1 h2 => ?_⟩
  · funext i j
    show (t₁ + t₂) * v i * star ((t₁ + t₂) * v j) =
      ((Complex.normSq (t₁ + t₂) : ℝ) : ℂ) * (v i * star (v j))
    rw [star_mul', ← Complex.mul_conj]
    simp only [Complex.star_def]
    ring
  · have n1 : Complex.normSq t₁ = 1 := by rw [Complex.normSq_eq_norm_sq, h1]; norm_num
    have n2 : Complex.normSq t₂ = 1 := by rw [Complex.normSq_eq_norm_sq, h2]; norm_num
    rw [Complex.normSq_add, n1, n2]
    simp [Complex.mul_re]
    ring

/-- **7. So the relative turn is seen: two runs that agree weigh twice what a run and its quarter turn weigh.** -/
theorem two_runs_that_agree_weigh_twice_two_a_quarter_turn_apart :
    Complex.normSq (1 + 1) = 2 * Complex.normSq (1 + I) := by
  simp [Complex.normSq_apply]; norm_num

/-- **8. So the side is derived, against the knock.** A knock of difference between a link's two ends is carried by
a link acting from the knock's side, and, unless the link is nought, by none acting from the other side. -/
theorem a_knock_of_difference_is_carried_by_a_link_from_the_knocks_side_and_by_none_from_the_other
    (u : Num4) (hu : u ≠ ⟨0, 0, 0, 0⟩) :
    (∃ u' : Num4, ∀ x : Num4, turnInPlace ⟨0, 1, 0, 0⟩ (qmul u x) = qmul u' x) ∧
      ¬ ∃ u' : Num4, ∀ x : Num4, turnInPlace ⟨0, 1, 0, 0⟩ (qmul x u) = qmul x u' := by
  refine ⟨⟨qmul ⟨0, 1, 0, 0⟩ u, fun x => ?_⟩, no_far_side_link_carries_one_knock_of_difference u hu⟩
  simp only [turnInPlace, qmul, Num4.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

end APFPaper5.TheSideOfALoopsTurn
