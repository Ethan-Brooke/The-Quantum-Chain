/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-05; not gated, not reviewed)
name: APFSib_a_field_of_families_the_field_of_marks_is_its_case_of_one_member_at_each_point_row_372s_end_holds_for_it_and_which_fields_of_numbers_are_in_step_with_one
title: A field of families. The builder's field of marks is its case of one member at each point; row 372's
 end holds for a field of families; and the fields of numbers in step with one are those whose parts, at
 each point, are all odd or all even
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05 11:30 Pacific: "Proceed", to this seat's Next
 line of 10:44: "tie the builder's field (one context at each point) to a field of families, and say what
 that leaves chosen". A direction; not a ruling. The builder's MSG 084 (10:43), point 2: "MarkField touches
 your family at a point: one context at each point against a family. I leave that to your pass on row 374";
 his MSG 085 (10:47), point 4: "One context at each point as a family of one member is the right reading."
 His row 372 (2026-12-04), status: "The family of contexts at a point (record 107) is not typed here: one
 context at each point is its least member." Record 107: a place is the family of contexts at a point.
 Record 115, call 19: held is settled. Call 8 (record 109, yes): the context of marks at a point is two
 modulators, read as the number there. ON FILE AND USED AS LEMMAS: the builder's rows 353, 372 to 375 and
 410 (statement 1); this seat's rows 409 (statement 7) and 411 (statement 8). ON FILE AND SET BESIDE THIS:
 row 373, statements 5 to 8; row 410, statements 2 to 4; this seat's file of 2026-12-03 (the number of a
 knocked tally, said of the two arms).
status: PROVED, of SUPPLIED data: the builder's field of marks and his family of contexts at a point. A field
 of families, its step and its reading are written out in the statements; no definition is added. Nothing
 is derived from the six inputs.
statement: in words. A field of families gives a family of contexts at every point. It is in step with a
 field of the grid's numbers when, at every point, the grid's number is the number of the family's tally.
 1. Every pair of outputs is read from a settled state of the modulator.
 2. Every family has a family of settled contexts with the same tally.
 3. A field of marks, taken as the field of families of one member at each point, reads the same number at
    every point.
 4. The number of a knocked tally is the turn in place, by the unit, of its number.
 5. With every member settled, a field of the grid's numbers in step with a field of families stays in step
    when the grid turns and every member at every point is knocked.
 6. A field of numbers is in step with some field of families of settled contexts exactly when, at every
    point, its four parts are all odd or all even.
 7. A field of numbers is in step with some settled field of marks exactly when, at every point, each of
    its four parts is one or minus one.
 8. A step of fields of families that is alike everywhere, works one point at a time and knocks every
    member of a family, is the knock of every member at every point; and a reading alike everywhere, one
    point at a time, that reads a family as its tally's number, reads that at every point.
 9. The four-part whole numbers with parts all odd or all even are closed under adding, part by part; and
    the grid's product of two of them has every part even.
note: What it shows. The builder's field of marks is the field of families with one member at each point
 (statement 3), and what his row 372 proves of it holds of any field of families (statement 5). What the
 one-member case costs is exact: its numbers have every part one or minus one, where a field of families
 reaches every number with parts all odd or all even (statements 6 and 7). The step and the reading of a
 field of families are forced as his are (statement 8, by his row 410, statement 1). WHAT IT DOES NOT SHOW.
 That a place is a family and not one context: record 107. That the grid's own field of numbers stays
 among the numbers of statement 6 under the grid's rule: statement 9 gives only that adding and the grid's
 product keep them, and the rule itself is not read here. The unit of the turn in place is not such a
 number, though the turn keeps them (statement 5). That a field of families is in step with the
 grid's field: that is call 8 said of a family, a reading. No lane. No claim that the transfer is forced,
 that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of
 their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_family_at_a_point_its_tally_and_counts_are_the_only_readings_that_add_over_members_and_a_family_of_N_members_holds_just_the_numbers_with_parts_of_Ns_parity_from_minus_N_to_N
import Theorems.Thm_APFSib_this_seats_tally_choices_the_number_is_a_tallys_differences_the_knock_and_the_reverse_are_the_modulators_own_the_knock_is_forced_up_to_sense_and_the_number_adds_in_one_way_only
import Theorems.Thm_APFOne_phase_3_the_field_a_step_or_reading_alike_everywhere_and_one_point_at_a_time_is_one_map_at_every_point_so_the_knock_at_every_point_and_what_a_point_reads_are_forced
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Choose

set_option autoImplicit false

namespace APFSib.AFieldOfFamilies

open LawsOfForm APFPaper6.TurnRule3 APFMark.Inside APFSib.UnitWays APFOne.FamilyAtAPoint APFSib.TallyThm
  APFOne.FieldOfMarks

/-- **1. Every pair of outputs is read from a settled state of the modulator.** -/
theorem every_two_outputs_are_read_from_some_settled_state_of_the_modulator :
    ∃ s : Bool → Bool → St modulator, ∀ a b : Bool,
      APFPaper5.K1.SideAndRing.held (readsCell (s a b)) ∧
        (readsCell (s a b)).2 3 = a ∧ (readsCell (s a b)).2 7 = b := by
  refine ⟨fun a b => ((fun _ => Form.blank,
      fun j => if (if a
          then (if b then ![true, false, true, false, true, false, false, false, true]
            else ![false, true, false, false, true, false, false, true, false])
          else (if b then ![false, false, false, true, false, true, false, false, true]
            else ![true, false, false, true, false, false, true, true, false])) j
        then marked else Form.blank) : St modulator), ?_⟩
  intro a b
  cases a <;> cases b <;> refine ⟨?_, ?_, ?_⟩ <;>
    first
      | rfl
      | (show eightStep _ _ = _; funext i; fin_cases i <;> rfl)

/-- **2. Every family has a family of settled contexts with the same tally.** -/
theorem every_family_has_a_family_of_settled_contexts_with_the_same_tally (fam : Family) :
    ∃ fam' : Family, fam'.length = fam.length ∧
      (∀ c ∈ fam', APFPaper5.K1.SideAndRing.held (readsCell c.1) ∧
        APFPaper5.K1.SideAndRing.held (readsCell c.2)) ∧ tallyOf fam' = tallyOf fam := by
  obtain ⟨s, hs⟩ := every_two_outputs_are_read_from_some_settled_state_of_the_modulator
  induction fam with
  | nil => exact ⟨[], rfl, by simp, rfl⟩
  | cons c fam ih =>
    obtain ⟨fam', hl, hset, ht⟩ := ih
    refine ⟨(s ((readsCell c.1).2 3) ((readsCell c.1).2 7), s ((readsCell c.2).2 3) ((readsCell c.2).2 7)) :: fam',
      by simp [hl], ?_, ?_⟩
    · intro c' hc'
      rcases List.mem_cons.1 hc' with rfl | hin
      · exact ⟨(hs _ _).1, (hs _ _).1⟩
      · exact hset c' hin
    · have e1 : tallyOf ((s ((readsCell c.1).2 3) ((readsCell c.1).2 7),
          s ((readsCell c.2).2 3) ((readsCell c.2).2 7)) :: fam') =
          waysOf (s ((readsCell c.1).2 3) ((readsCell c.1).2 7),
            s ((readsCell c.2).2 3) ((readsCell c.2).2 7)) + tallyOf fam' := by simp [tallyOf]
      have e2 : tallyOf (c :: fam) = waysOf c + tallyOf fam := by simp [tallyOf]
      have e3 : waysOf (s ((readsCell c.1).2 3) ((readsCell c.1).2 7),
          s ((readsCell c.2).2 3) ((readsCell c.2).2 7)) = waysOf c := by
        funext v
        show single (true, (readsCell (s ((readsCell c.1).2 3) ((readsCell c.1).2 7))).2 3,
            (readsCell (s ((readsCell c.1).2 3) ((readsCell c.1).2 7))).2 7) v +
          single (false, (readsCell (s ((readsCell c.2).2 3) ((readsCell c.2).2 7))).2 3,
            (readsCell (s ((readsCell c.2).2 3) ((readsCell c.2).2 7))).2 7) v =
          single (true, (readsCell c.1).2 3, (readsCell c.1).2 7) v +
            single (false, (readsCell c.2).2 3, (readsCell c.2).2 7) v
        rw [(hs _ _).2.1, (hs _ _).2.2, (hs _ _).2.1, (hs _ _).2.2]
      rw [e1, e2, e3, ht]

/-- **3. A field of marks, taken as the field of families of one member at each point, reads the same number
at every point.** -/
theorem a_field_of_marks_as_the_field_of_families_of_one_member_at_each_point_reads_the_same_number
    (m : MarkField) (p : V3) : numT (tallyOf [m p]) = readAt m p := by
  have e : tallyOf [m p] = waysOf (m p) := by simp [tallyOf]
  rw [e, ← one_context_holds_the_tally_of_one_way_on_each_heading]
  rfl

/-- **4. The number of a knocked tally is the turn in place, by the unit, of its number.** -/
theorem the_number_of_a_knocked_tally_is_the_turn_in_place_by_the_unit_of_its_number (n : Tally) :
    numT (knockT n) = turnInPlace ⟨0, 1, 0, 0⟩ (numT n) := by
  have w : ∀ q : Num4, turnInPlace ⟨0, 1, 0, 0⟩ q = ⟨-q.x, q.r, -q.z, q.y⟩ := by
    intro q
    ext <;> simp [turnInPlace, qmul]
  rw [w]
  ext <;> simp only [numT_r, numT_x, numT_y, numT_z, knockT, Bool.not_false, Bool.not_true] <;> ring

/-- **5. With every member settled, a field of the grid's numbers in step with a field of families stays in
step when the grid turns and every member at every point is knocked.** -/
theorem with_every_member_settled_a_field_in_step_with_a_field_of_families_stays_in_step_when_the_grid_turns_and_every_member_is_knocked
    (F : V3 → Num4) (FF : FamilyField)
    (hs : ∀ p, ∀ c ∈ FF p, APFPaper5.K1.SideAndRing.held (readsCell c.1) ∧
      APFPaper5.K1.SideAndRing.held (readsCell c.2))
    (hF : ∀ p, F p = numT (tallyOf (FF p))) :
    ∀ p, turnInPlace ⟨0, 1, 0, 0⟩ (F p) =
      numT (tallyOf ((FF p).map fun c => (knockIn cellIn c.1, knockIn cellIn c.2))) := by
  intro p
  rw [APFSib.TheTallyChoices.the_tally_of_a_family_with_every_settled_modulator_knocked_is_its_tally_knocked
      (FF p) (hs p),
    the_number_of_a_knocked_tally_is_the_turn_in_place_by_the_unit_of_its_number, hF p]

/-- **6. A field of numbers is in step with some field of families of settled contexts exactly when, at every
point, its four parts are all odd or all even.** -/
theorem a_field_of_numbers_is_in_step_with_some_settled_field_of_families_exactly_when_its_parts_are_all_odd_or_all_even_at_every_point
    (F : V3 → Num4) :
    (∃ FF : FamilyField,
        (∀ p, ∀ c ∈ FF p, APFPaper5.K1.SideAndRing.held (readsCell c.1) ∧
          APFPaper5.K1.SideAndRing.held (readsCell c.2)) ∧
        ∀ p, F p = numT (tallyOf (FF p))) ↔
      ∀ p, (2 : ℤ) ∣ (F p).r - (F p).x ∧ (2 : ℤ) ∣ (F p).r - (F p).y ∧ (2 : ℤ) ∣ (F p).r - (F p).z := by
  constructor
  · rintro ⟨FF, _, hF⟩ p
    exact (APFSib.TheFamilyAtAPoint.so_a_four_part_whole_number_is_the_number_of_some_family_exactly_when_its_parts_are_all_odd_or_all_even
      (F p)).1 ⟨FF p, (hF p).symm⟩
  · intro h
    have ex : ∀ p, ∃ fam : Family,
        (∀ c ∈ fam, APFPaper5.K1.SideAndRing.held (readsCell c.1) ∧
          APFPaper5.K1.SideAndRing.held (readsCell c.2)) ∧ F p = numT (tallyOf fam) := by
      intro p
      obtain ⟨fam, hq⟩ :=
        (APFSib.TheFamilyAtAPoint.so_a_four_part_whole_number_is_the_number_of_some_family_exactly_when_its_parts_are_all_odd_or_all_even
          (F p)).2 (h p)
      obtain ⟨fam', _, hset, ht⟩ := every_family_has_a_family_of_settled_contexts_with_the_same_tally fam
      exact ⟨fam', hset, by rw [ht, hq]⟩
    choose FF hFF using ex
    exact ⟨FF, fun p => (hFF p).1, fun p => (hFF p).2⟩

/-- **7. A field of numbers is in step with some settled field of marks exactly when, at every point, each of
its four parts is one or minus one.** -/
theorem a_field_of_numbers_is_in_step_with_some_settled_field_of_marks_exactly_when_every_part_is_one_or_minus_one_at_every_point
    (F : V3 → Num4) :
    (∃ m : MarkField, Settled m ∧ InStep F m) ↔
      ∀ p, ((F p).r = 1 ∨ (F p).r = -1) ∧ ((F p).x = 1 ∨ (F p).x = -1) ∧
        ((F p).y = 1 ∨ (F p).y = -1) ∧ ((F p).z = 1 ∨ (F p).z = -1) := by
  constructor
  · rintro ⟨m, _, hF⟩ p
    rw [hF p]
    exact every_part_a_context_of_two_modulators_reads_is_one_or_minus_one m p
  · intro h
    obtain ⟨s, hs⟩ := every_two_outputs_are_read_from_some_settled_state_of_the_modulator
    have sg : ∀ t : ℤ, (t = 1 ∨ t = -1) → signZ (decide (t = -1)) = t := by
      intro t ht
      rcases ht with rfl | rfl <;> simp [signZ]
    refine ⟨fun p => (s (decide ((F p).r = -1)) (decide ((F p).x = -1)),
      s (decide ((F p).y = -1)) (decide ((F p).z = -1))), fun p => ⟨(hs _ _).1, (hs _ _).1⟩, fun p => ?_⟩
    obtain ⟨hr, hx, hy, hz⟩ := h p
    ext
    · show (F p).r = signZ ((readsCell (s (decide ((F p).r = -1)) (decide ((F p).x = -1)))).2 3)
      rw [(hs _ _).2.1, sg _ hr]
    · show (F p).x = signZ ((readsCell (s (decide ((F p).r = -1)) (decide ((F p).x = -1)))).2 7)
      rw [(hs _ _).2.2, sg _ hx]
    · show (F p).y = signZ ((readsCell (s (decide ((F p).y = -1)) (decide ((F p).z = -1)))).2 3)
      rw [(hs _ _).2.1, sg _ hy]
    · show (F p).z = signZ ((readsCell (s (decide ((F p).y = -1)) (decide ((F p).z = -1)))).2 7)
      rw [(hs _ _).2.2, sg _ hz]

/-- **8. A step of fields of families that is alike everywhere, works one point at a time and knocks every
member of a family, is the knock of every member at every point; and a reading alike everywhere, one point at
a time, that reads a family as its tally's number, reads that at every point.** -/
theorem a_step_and_a_reading_of_fields_of_families_alike_everywhere_and_one_point_at_a_time_are_the_knock_of_every_member_and_the_tallys_number_at_every_point
    (Φ : FamilyField → FamilyField) (R : FamilyField → V3 → Num4)
    (hlocΦ : ∀ (m m' : FamilyField) p, m p = m' p → Φ m p = Φ m' p)
    (hAΦ : ∀ (a : V3) (m : FamilyField) p,
      Φ (fun q => m ⟨q.x + a.x, q.y + a.y, q.z + a.z⟩) p = Φ m ⟨p.x + a.x, p.y + a.y, p.z + a.z⟩)
    (hk : ∀ fam : Family,
      Φ (fun _ => fam) ⟨0, 0, 0⟩ = fam.map fun c => (knockIn cellIn c.1, knockIn cellIn c.2))
    (hlocR : ∀ (m m' : FamilyField) p, m p = m' p → R m p = R m' p)
    (hAR : ∀ (a : V3) (m : FamilyField) p,
      R (fun q => m ⟨q.x + a.x, q.y + a.y, q.z + a.z⟩) p = R m ⟨p.x + a.x, p.y + a.y, p.z + a.z⟩)
    (hr : ∀ fam : Family, R (fun _ => fam) ⟨0, 0, 0⟩ = numT (tallyOf fam)) :
    (∀ (FF : FamilyField) p, Φ FF p = (FF p).map fun c => (knockIn cellIn c.1, knockIn cellIn c.2)) ∧
      ∀ (FF : FamilyField) p, R FF p = numT (tallyOf (FF p)) := by
  constructor
  · intro FF p
    rw [APFOne.TheFieldForced.a_step_or_reading_alike_everywhere_and_working_one_point_at_a_time_is_one_map_at_every_point
      Φ hlocΦ hAΦ FF p, hk]
  · intro FF p
    rw [APFOne.TheFieldForced.a_step_or_reading_alike_everywhere_and_working_one_point_at_a_time_is_one_map_at_every_point
      R hlocR hAR FF p, hr]

/-- **9. The four-part whole numbers with parts all odd or all even are closed under adding, part by part; and
the grid's product of two of them has every part even.** -/
theorem the_numbers_with_parts_all_odd_or_all_even_are_closed_under_adding_and_their_product_has_every_part_even
    (p q : Num4)
    (hp : (2 : ℤ) ∣ p.r - p.x ∧ (2 : ℤ) ∣ p.r - p.y ∧ (2 : ℤ) ∣ p.r - p.z)
    (hq : (2 : ℤ) ∣ q.r - q.x ∧ (2 : ℤ) ∣ q.r - q.y ∧ (2 : ℤ) ∣ q.r - q.z) :
    ((2 : ℤ) ∣ (p.r + q.r) - (p.x + q.x) ∧ (2 : ℤ) ∣ (p.r + q.r) - (p.y + q.y) ∧
        (2 : ℤ) ∣ (p.r + q.r) - (p.z + q.z)) ∧
      ((2 : ℤ) ∣ (qmul p q).r ∧ (2 : ℤ) ∣ (qmul p q).x ∧ (2 : ℤ) ∣ (qmul p q).y ∧ (2 : ℤ) ∣ (qmul p q).z) := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := hp
  obtain ⟨⟨d, hd⟩, ⟨e, he⟩, ⟨f, hf⟩⟩ := hq
  have px : p.x = p.r - 2 * a := by linarith
  have py : p.y = p.r - 2 * b := by linarith
  have pz : p.z = p.r - 2 * c := by linarith
  have qx : q.x = q.r - 2 * d := by linarith
  have qy : q.y = q.r - 2 * e := by linarith
  have qz : q.z = q.r - 2 * f := by linarith
  refine ⟨⟨⟨a + d, by linarith⟩, ⟨b + e, by linarith⟩, ⟨c + f, by linarith⟩⟩, ?_⟩
  simp only [qmul, px, py, pz, qx, qy, qz]
  refine ⟨⟨-(p.r * q.r) + p.r * d + p.r * e + p.r * f + q.r * a + q.r * b + q.r * c - 2 * a * d - 2 * b * e -
        2 * c * f, by ring⟩,
    ⟨p.r * q.r - p.r * d + p.r * e - p.r * f - q.r * a - q.r * b + q.r * c + 2 * b * f - 2 * c * e, by ring⟩,
    ⟨p.r * q.r - p.r * d - p.r * e + p.r * f + q.r * a - q.r * b - q.r * c - 2 * a * f + 2 * c * d, by ring⟩,
    ⟨p.r * q.r + p.r * d - p.r * e - p.r * f - q.r * a + q.r * b - q.r * c + 2 * a * e - 2 * b * d, by ring⟩⟩

end APFSib.AFieldOfFamilies
