/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-05; not gated, not reviewed)
name: APFSib_one_round_of_the_rule_in_place_is_eight_times_every_field_on_the_six_headings_so_no_laying_makes_the_rules_record_one_turn_on_all_three_axes_the_eighth_turn_is_moved_not_removed
title: One round of the rule in place is eight times every field on the six headings, plain. So no three
 layings make the rule's record one turn on all three axes, and the eighth turn that three turns of the
 world of marks hold can be moved between the records of a round but not removed
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05 23:01 Pacific: "Yes", to this seat's Next line: the
 caution from 22:29 is still open; in the world of marks six turns are the knock, on the six headings as
 laid a full round is a plain 8; settling whether that difference belongs to the rule or to the laying
 decides whether the knock is in the rule's own rounds. A direction; not a ruling. Claimed in MSG 168,
 23:04.
 ON FILE, named and not repeated. The builder's three_records_carry_a_ramp_of_a_two_part_number, November:
 three records of the rule carry a ramp of a two-part number, eightfold. This seat's row 440: on a field
 laid on the first axis three records of the rule are one round of the mended world, whose third record
 brings two-and-two-units from the near side; in place three mended turns and that factor are eight times
 the number. This seat's row 442: the builder's world of marks is the rule in a laying with the two middle
 parts turned over. The builder's three_turns_bring_each_heading_back_to_itself, November: three turns are
 twice the part, an eighth turn on. This seat's files of 27 November and 3 December: six turns to the next
 axis are eight times the common knock. The builder's definition of the mark and the making, whose header
 names as supplied that the three turns act alike.
 Searched for and not found on file: three records of the table in place for every field on the six
 headings; any statement about layings other than the ones typed; the product of the near factors of a
 round.
status: PROVED. Arithmetic on the grid's numbers, the builder's table of one record, his turn and this seat's
 mended turn. No definition is added. A laying is any map from a number to six headings.
statement: in words. In place: the table of one record, at one place.
 1. ONE ROUND OF THE RULE IN PLACE IS EIGHT TIMES EVERY FIELD ON THE SIX HEADINGS. Three records of the
    table bring every heading's number back, eightfold, with no turn.
 2. TWO ROUNDS IN PLACE ARE SIXTY-FOUR TIMES THE FIELD. So no knock is in the rule's own rounds in place.
 3. ANY TICKS THAT THE RULE'S RECORD CARRIES ROUND THE THREE AXES THROUGH THREE LAYINGS ARE TOGETHER
    EIGHTFOLD. Where the first laying is one-to-one and takes eight times a number to eight times its
    headings, and the rule's record of each laying is the next laying of a tick, the three ticks one after
    another are eight times the number.
 4. SO NO THREE LAYINGS MAKE THE RULE'S RECORD ONE TURN ON ALL THREE AXES, for the builder's turn or for the
    mended turn: three of either are not eight times the number.
 5. WITH A NEAR FACTOR AT EACH RECORD, THE THREE FACTORS OF A ROUND ARE FIXED TOGETHER. Where each record
    is the next laying of the mended turn times a number on the first heading from the near side, the
    product of the three numbers times two-less-two-units is eight. For the builder's turn it is their
    product times two-and-two-units.
 6. A number on the first heading whose product with two-less-two-units is eight is two-and-two-units; with
    two-and-two-units, it is two-less-two-units.
note: What it shows. The difference found at 22:29 is no accident of this seat's laying, and it is not in
 the rule. The rule's round in place is plain (1). Three turns of the world of marks are one-and-the-unit
 doubled (the builder, November). So whatever layings are used, the world of marks with one turn on all
 three axes is not the rule's record on all three (4); and where a near factor is allowed, the factors of a
 round multiply to a fixed number, so the eighth turn can be moved between the records and not removed
 (5, 6). The six turns that are the knock, eightfold, are six turns of the world of marks; the rule's own
 two rounds in place are sixty-four times the field, with no knock (2).
 WHAT IT DOES NOT SHOW. Anything of a field that is not in place: a record of a field moves its headings to
 the neighbours. That no laying of another kind does it, one that is not one-to-one or does not keep
 eightfold. That the rule on file is the ledger's rule. Which side a link's number multiplies from. That
 the three turns of the world of marks should or should not act alike: that is supplied in the builder's
 definition, and the world of marks is his lane. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Definitions.Def_APFPaper6_OneAxisRule
import Definitions.Def_APFPaper6_MarkAndMaking
import Definitions.Def_APFSib_TheWorldOfMarksWithTheTurnMended
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace APFSib.TheRoundOfTheRuleIsPlain

open APFPaper6.TurnRule3 APFPaper6.MarkWorld APFSib.MendedMarks

/-- **1. One round of the rule in place is eight times every field on the six headings.** -/
theorem one_round_of_the_rule_in_place_is_eight_times_every_field_on_the_six_headings (X : Headings6) :
    tableStep3N (tableStep3N (tableStep3N X)) = h6scale 8 X := by
  ext <;> simp only [tableStep3N, h6scale, nscale, nadd, qmul] <;> ring

/-- **2. Two rounds in place are sixty-four times the field.** -/
theorem two_rounds_of_the_rule_in_place_are_sixty_four_times_the_field (X : Headings6) :
    tableStep3N (tableStep3N (tableStep3N (tableStep3N (tableStep3N (tableStep3N X))))) =
      h6scale 64 X := by
  rw [one_round_of_the_rule_in_place_is_eight_times_every_field_on_the_six_headings X,
    one_round_of_the_rule_in_place_is_eight_times_every_field_on_the_six_headings (h6scale 8 X)]
  ext <;> simp only [h6scale, nscale] <;> ring

/-- **3. Any ticks that the rule's record carries round the three axes through three layings are together
eightfold.** -/
theorem ticks_that_the_rules_record_carries_round_the_three_axes_through_three_layings_are_together_eightfold
    (τ1 τ2 τ3 : Num4 → Num4) (L1 L2 L3 : Num4 → Headings6)
    (hinj : ∀ q q' : Num4, L1 q = L1 q' → q = q')
    (h8 : ∀ q : Num4, L1 (qmul ⟨8, 0, 0, 0⟩ q) = h6scale 8 (L1 q))
    (h1 : ∀ q : Num4, tableStep3N (L1 q) = L2 (τ1 q))
    (h2 : ∀ q : Num4, tableStep3N (L2 q) = L3 (τ2 q))
    (h3 : ∀ q : Num4, tableStep3N (L3 q) = L1 (τ3 q)) :
    ∀ q : Num4, τ3 (τ2 (τ1 q)) = qmul ⟨8, 0, 0, 0⟩ q := by
  intro q
  apply hinj
  rw [h8, ← one_round_of_the_rule_in_place_is_eight_times_every_field_on_the_six_headings (L1 q),
    h1, h2, h3]

/-- **4. So no three layings make the rule's record one turn on all three axes,** for the builder's turn or
for the mended turn. -/
theorem no_three_layings_make_the_rules_record_one_turn_on_all_three_axes
    (L1 L2 L3 : Num4 → Headings6)
    (hinj : ∀ q q' : Num4, L1 q = L1 q' → q = q')
    (h8 : ∀ q : Num4, L1 (qmul ⟨8, 0, 0, 0⟩ q) = h6scale 8 (L1 q)) :
    (¬ ((∀ q : Num4, tableStep3N (L1 q) = L2 (relay q)) ∧
          (∀ q : Num4, tableStep3N (L2 q) = L3 (relay q)) ∧
          ∀ q : Num4, tableStep3N (L3 q) = L1 (relay q))) ∧
      ¬ ((∀ q : Num4, tableStep3N (L1 q) = L2 (relayM q)) ∧
          (∀ q : Num4, tableStep3N (L2 q) = L3 (relayM q)) ∧
          ∀ q : Num4, tableStep3N (L3 q) = L1 (relayM q)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have e := congrArg Num4.r
      (ticks_that_the_rules_record_carries_round_the_three_axes_through_three_layings_are_together_eightfold
        relay relay relay L1 L2 L3 hinj h8 h.1 h.2.1 h.2.2 ⟨1, 0, 0, 0⟩)
    simp only [relay, qmul] at e
    omega
  · have e := congrArg Num4.r
      (ticks_that_the_rules_record_carries_round_the_three_axes_through_three_layings_are_together_eightfold
        relayM relayM relayM L1 L2 L3 hinj h8 h.1 h.2.1 h.2.2 ⟨1, 0, 0, 0⟩)
    simp only [relayM, qmul] at e
    omega

/-- **5. With a near factor at each record, the three factors of a round are fixed together.** -/
theorem with_a_near_factor_at_each_record_the_three_factors_of_a_round_are_fixed_together
    (L1 L2 L3 : Num4 → Headings6)
    (hinj : ∀ q q' : Num4, L1 q = L1 q' → q = q')
    (h8 : ∀ q : Num4, L1 (qmul ⟨8, 0, 0, 0⟩ q) = h6scale 8 (L1 q))
    (s1 t1 s2 t2 s3 t3 : ℤ) :
    ((∀ q : Num4, tableStep3N (L1 q) = L2 (qmul ⟨s1, t1, 0, 0⟩ (relayM q))) →
        (∀ q : Num4, tableStep3N (L2 q) = L3 (qmul ⟨s2, t2, 0, 0⟩ (relayM q))) →
        (∀ q : Num4, tableStep3N (L3 q) = L1 (qmul ⟨s3, t3, 0, 0⟩ (relayM q))) →
        qmul (qmul ⟨s3, t3, 0, 0⟩ (qmul ⟨s2, t2, 0, 0⟩ ⟨s1, t1, 0, 0⟩)) ⟨2, -2, 0, 0⟩ =
          ⟨8, 0, 0, 0⟩) ∧
      ((∀ q : Num4, tableStep3N (L1 q) = L2 (qmul ⟨s1, t1, 0, 0⟩ (relay q))) →
        (∀ q : Num4, tableStep3N (L2 q) = L3 (qmul ⟨s2, t2, 0, 0⟩ (relay q))) →
        (∀ q : Num4, tableStep3N (L3 q) = L1 (qmul ⟨s3, t3, 0, 0⟩ (relay q))) →
        qmul (qmul ⟨s3, t3, 0, 0⟩ (qmul ⟨s2, t2, 0, 0⟩ ⟨s1, t1, 0, 0⟩)) ⟨2, 2, 0, 0⟩ =
          ⟨8, 0, 0, 0⟩) := by
  refine ⟨fun h1 h2 h3 => ?_, fun h1 h2 h3 => ?_⟩
  · have e :=
      ticks_that_the_rules_record_carries_round_the_three_axes_through_three_layings_are_together_eightfold
        (fun q => qmul ⟨s1, t1, 0, 0⟩ (relayM q)) (fun q => qmul ⟨s2, t2, 0, 0⟩ (relayM q))
        (fun q => qmul ⟨s3, t3, 0, 0⟩ (relayM q)) L1 L2 L3 hinj h8 h1 h2 h3 ⟨1, 0, 0, 0⟩
    have er := congrArg Num4.r e
    have ex := congrArg Num4.x e
    have ey := congrArg Num4.y e
    have ez := congrArg Num4.z e
    simp only [relayM, qmul] at er ex ey ez
    refine Num4.ext ?_ ?_ ?_ ?_ <;> simp only [qmul]
    · linear_combination er
    · linear_combination ex
    · linear_combination ey
    · linear_combination ez
  · have e :=
      ticks_that_the_rules_record_carries_round_the_three_axes_through_three_layings_are_together_eightfold
        (fun q => qmul ⟨s1, t1, 0, 0⟩ (relay q)) (fun q => qmul ⟨s2, t2, 0, 0⟩ (relay q))
        (fun q => qmul ⟨s3, t3, 0, 0⟩ (relay q)) L1 L2 L3 hinj h8 h1 h2 h3 ⟨1, 0, 0, 0⟩
    have er := congrArg Num4.r e
    have ex := congrArg Num4.x e
    have ey := congrArg Num4.y e
    have ez := congrArg Num4.z e
    simp only [relay, qmul] at er ex ey ez
    refine Num4.ext ?_ ?_ ?_ ?_ <;> simp only [qmul]
    · linear_combination er
    · linear_combination ex
    · linear_combination ey
    · linear_combination ez

/-- **6. A number on the first heading whose product with two-less-two-units is eight is
two-and-two-units; with two-and-two-units, it is two-less-two-units.** -/
theorem a_number_on_the_first_heading_whose_product_with_two_less_two_units_is_eight_is_two_and_two_units_and_the_other_way_round
    (p q : ℤ) :
    (qmul ⟨p, q, 0, 0⟩ ⟨2, -2, 0, 0⟩ = ⟨8, 0, 0, 0⟩ ↔ p = 2 ∧ q = 2) ∧
      (qmul ⟨p, q, 0, 0⟩ ⟨2, 2, 0, 0⟩ = ⟨8, 0, 0, 0⟩ ↔ p = 2 ∧ q = -2) := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · simp only [qmul, Num4.mk.injEq] at h
    omega
  · obtain ⟨hp, hq⟩ := h
    subst hp
    subst hq
    ext <;> simp only [qmul] <;> ring
  · simp only [qmul, Num4.mk.injEq] at h
    omega
  · obtain ⟨hp, hq⟩ := h
    subst hp
    subst hq
    ext <;> simp only [qmul] <;> ring

end APFSib.TheRoundOfTheRuleIsPlain
