/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_what_two_ways_from_one_heading_count_together_is_a_two_part_number_about_that_heading
title: With three directions, under the rule now on file and under the rule with six headings alike, for every number of records: a way's number carries the unit of its first heading to the unit of its last; so what two ways from one heading that end with one heading count together goes with the unit of that first heading, and has no part along the other two axes
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-20 14:53 HST, to this seat's question "Shall I tee up the choice between
 the two rules, now that this is known?": "Yes, dive quantum and gauge implications for both". A
 direction; no ruling. Def_APFPaper6_WaysByTheirHeadings3 (this pass).
 Thm_APFPaper6_with_three_directions_the_rule_on_file_stays_on_one_line_for_a_round_and_the_six_heading_rule_does_not
 (pass 119), whose two worked ways are read here as lists of records. His ruling of 2026-11-19
 07:30 HST that a corner of a way is a quarter turn of what it holds; his ruling of 2026-11-19
 13:31 HST that at a place with three directions a way holds one two-part number and nothing more.
consumes_inputs: none.
statement: on the grid world's own corner numbers with three directions.
 (numbers_multiply_whichever_two_are_taken_first) the product of three four-part numbers does not
 depend on which two are multiplied first.
 (a_corner_number_of_the_six_heading_rule_carries_the_unit_of_the_heading_before_to_the_unit_of_the_heading_after)
 for the rule with six headings and reversed corners: a corner number times the unit of the heading
 before is the unit of the heading after times that corner number.
 (a_corner_number_of_the_rule_on_file_carries_the_unit_of_the_heading_before_to_the_unit_of_the_heading_after)
 the same for the numbers of one record of any kind of the rule now on file.
 (a_ways_number_carries_the_unit_of_its_first_heading_to_the_unit_of_its_last) for any rule whose
 corner numbers do that, and any way of any number of records: the way's number times the unit of its
 first heading is the unit of its last heading times the way's number.
 (the_mirror_of_a_number_that_carries_one_unit_to_another_carries_it_back) if a number times a first
 number with no plain part is a second number with no plain part times it, then its mirror times the
 second is the first times its mirror.
 (what_two_ways_from_one_heading_to_one_heading_count_together_goes_with_the_unit_of_that_heading)
 for any such rule and any two ways from one heading that end with one heading: the mirror of the
 one's number times the other's, times the unit of the first heading, is that unit times it.
 (a_number_that_goes_with_the_unit_of_a_heading_has_no_part_along_the_other_two_axes) a four-part
 number that goes with the unit of a heading in that way has nothing in the two parts along the other
 two axes.
 (under_the_six_heading_rule_what_two_ways_count_together_goes_with_the_unit_of_the_first_heading)
 and
 (under_the_rule_on_file_what_two_ways_count_together_goes_with_the_unit_of_the_first_heading) the
 two rules, each for every number of records and every kind of record.
 (the_two_worked_ways_of_the_six_heading_rule_as_lists_of_records) the two ways of pass 119 written as
 lists have the numbers given there.
 (one_round_of_the_rule_on_file_as_a_list_of_records) the number of a way through one round, as pass
 119 has it, is the number of the way written as a list of its six records.
reading: with three directions a way's number has four parts, and what two ways from one start count
 together has only two: a plain part and a part along the heading they started with. That holds for
 both rules and for every number of records. The two rules differ in the second of those two parts:
 pass 119 typed it nothing for one round of the rule now on file, and not nothing under six headings.
not_claimed: that the second part is nothing for every number of rounds of the rule now on file: BY
 HAND, and by machine to eighteen records. That under six headings the turn between two ways is always
 a whole number of eighth turns: by machine only, to six records. That the turn is half the part of
 the sphere of headings swept between the two ways: by hand only. That two ways which end with one
 heading end at one place: the theorems here ask only for one last heading, so they hold of ways
 that meet and of more. That either rule is the ledger's rule. A chance. Born.
-/
import Definitions.Def_APFPaper6_WaysByTheirHeadings3
import Mathlib.Tactic.Linarith

set_option autoImplicit false
namespace APFPaper6.TurnRule3

/-- The product of three four-part numbers does not depend on which two are multiplied first. -/
theorem numbers_multiply_whichever_two_are_taken_first (a b c : Num4) :
    qmul (qmul a b) c = qmul a (qmul b c) := by
  ext <;> simp only [qmul] <;> ring

/-- Six headings: a corner number carries the unit of the heading before to the unit of the heading
after. -/
theorem a_corner_number_of_the_six_heading_rule_carries_the_unit_of_the_heading_before_to_the_unit_of_the_heading_after :
    ∀ h b : Heading,
      qmul (cornerNumK h b) (headUnit h) = qmul (headUnit b) (cornerNumK h b) := by
  intro h b
  cases h <;> cases b <;> decide

/-- The rule now on file: the number of one record of any kind does the same. -/
theorem a_corner_number_of_the_rule_on_file_carries_the_unit_of_the_heading_before_to_the_unit_of_the_heading_after
    (s r1 r2 : ℤ) :
    ∀ h b : Heading,
      qmul (cornerNumF s r1 r2 h b) (headUnit h) = qmul (headUnit b) (cornerNumF s r1 r2 h b) := by
  intro h b
  cases h <;> cases b <;>
    (ext <;> simp [cornerNumF, axisOf, qmul, headUnit, along, cross, headVec])

/-- A way's number carries the unit of its first heading to the unit of its last. -/
theorem a_ways_number_carries_the_unit_of_its_first_heading_to_the_unit_of_its_last {K : Type}
    (c : K → Heading → Heading → Num4)
    (hc : ∀ (k : K) (h b : Heading),
      qmul (c k h b) (headUnit h) = qmul (headUnit b) (c k h b)) :
    ∀ (ms : List (K × Heading)) (h : Heading),
      qmul (wayNumG c h ms) (headUnit h) = qmul (headUnit (wayEndG h ms)) (wayNumG c h ms) := by
  intro ms
  induction ms with
  | nil =>
    intro h
    ext <;> simp [wayNumG, wayEndG, qmul]
  | cons km ms ih =>
    intro h
    show qmul (qmul (wayNumG c km.2 ms) (c km.1 h km.2)) (headUnit h) =
      qmul (headUnit (wayEndG km.2 ms)) (qmul (wayNumG c km.2 ms) (c km.1 h km.2))
    calc qmul (qmul (wayNumG c km.2 ms) (c km.1 h km.2)) (headUnit h)
        = qmul (wayNumG c km.2 ms) (qmul (c km.1 h km.2) (headUnit h)) :=
          numbers_multiply_whichever_two_are_taken_first _ _ _
      _ = qmul (wayNumG c km.2 ms) (qmul (headUnit km.2) (c km.1 h km.2)) := by rw [hc]
      _ = qmul (qmul (wayNumG c km.2 ms) (headUnit km.2)) (c km.1 h km.2) :=
          (numbers_multiply_whichever_two_are_taken_first _ _ _).symm
      _ = qmul (qmul (headUnit (wayEndG km.2 ms)) (wayNumG c km.2 ms)) (c km.1 h km.2) := by
          rw [ih]
      _ = qmul (headUnit (wayEndG km.2 ms)) (qmul (wayNumG c km.2 ms) (c km.1 h km.2)) :=
          numbers_multiply_whichever_two_are_taken_first _ _ _

/-- If a number carries one number with no plain part to another, its mirror carries the second
back to the first. -/
theorem the_mirror_of_a_number_that_carries_one_unit_to_another_carries_it_back
    (a u g : Num4) (hu : u.r = 0) (hg : g.r = 0) (h : qmul a u = qmul g a) :
    qmul (qconj a) g = qmul u (qconj a) := by
  have h1 := congrArg Num4.r h
  have h2 := congrArg Num4.x h
  have h3 := congrArg Num4.y h
  have h4 := congrArg Num4.z h
  simp only [qmul] at h1 h2 h3 h4
  rw [hu, hg] at h1 h2 h3 h4
  ext <;> simp only [qmul, qconj] <;> rw [hu, hg] <;> linarith

/-- What two ways from one heading that end with one heading count together goes with the unit of
that first heading. -/
theorem what_two_ways_from_one_heading_to_one_heading_count_together_goes_with_the_unit_of_that_heading
    {K : Type} (c : K → Heading → Heading → Num4)
    (hc : ∀ (k : K) (h b : Heading),
      qmul (c k h b) (headUnit h) = qmul (headUnit b) (c k h b))
    (h : Heading) (ms ns : List (K × Heading)) (hend : wayEndG h ms = wayEndG h ns) :
    qmul (qmul (qconj (wayNumG c h ms)) (wayNumG c h ns)) (headUnit h) =
      qmul (headUnit h) (qmul (qconj (wayNumG c h ms)) (wayNumG c h ns)) := by
  have h1 := a_ways_number_carries_the_unit_of_its_first_heading_to_the_unit_of_its_last c hc ms h
  have h2 := a_ways_number_carries_the_unit_of_its_first_heading_to_the_unit_of_its_last c hc ns h
  have h3 := the_mirror_of_a_number_that_carries_one_unit_to_another_carries_it_back
    (wayNumG c h ms) (headUnit h) (headUnit (wayEndG h ms)) rfl rfl h1
  calc qmul (qmul (qconj (wayNumG c h ms)) (wayNumG c h ns)) (headUnit h)
      = qmul (qconj (wayNumG c h ms)) (qmul (wayNumG c h ns) (headUnit h)) :=
        numbers_multiply_whichever_two_are_taken_first _ _ _
    _ = qmul (qconj (wayNumG c h ms)) (qmul (headUnit (wayEndG h ns)) (wayNumG c h ns)) := by
        rw [h2]
    _ = qmul (qmul (qconj (wayNumG c h ms)) (headUnit (wayEndG h ns))) (wayNumG c h ns) :=
        (numbers_multiply_whichever_two_are_taken_first _ _ _).symm
    _ = qmul (qmul (headUnit h) (qconj (wayNumG c h ms))) (wayNumG c h ns) := by
        rw [← hend, h3]
    _ = qmul (headUnit h) (qmul (qconj (wayNumG c h ms)) (wayNumG c h ns)) :=
        numbers_multiply_whichever_two_are_taken_first _ _ _

/-- A number that goes with the unit of a heading has nothing along the other two axes. -/
theorem a_number_that_goes_with_the_unit_of_a_heading_has_no_part_along_the_other_two_axes
    (p : Num4) (h : Heading) (hp : qmul p (headUnit h) = qmul (headUnit h) p) :
    ((h = .px ∨ h = .mx) → p.y = 0 ∧ p.z = 0) ∧ ((h = .py ∨ h = .my) → p.x = 0 ∧ p.z = 0) ∧
      ((h = .pz ∨ h = .mz) → p.x = 0 ∧ p.y = 0) := by
  have h1 := congrArg Num4.x hp
  have h2 := congrArg Num4.y hp
  have h3 := congrArg Num4.z hp
  cases h <;> simp [qmul, headUnit, along, headVec] at h1 h2 h3 ⊢ <;> omega

/-- Six headings, every number of records. -/
theorem under_the_six_heading_rule_what_two_ways_count_together_goes_with_the_unit_of_the_first_heading
    (h : Heading) (ms ns : List (Unit × Heading)) (hend : wayEndG h ms = wayEndG h ns) :
    qmul (qmul (qconj (wayNumG (fun _ => cornerNumK) h ms)) (wayNumG (fun _ => cornerNumK) h ns))
        (headUnit h) =
      qmul (headUnit h)
        (qmul (qconj (wayNumG (fun _ => cornerNumK) h ms)) (wayNumG (fun _ => cornerNumK) h ns)) :=
  what_two_ways_from_one_heading_to_one_heading_count_together_goes_with_the_unit_of_that_heading
    (fun _ => cornerNumK)
    (fun _ =>
      a_corner_number_of_the_six_heading_rule_carries_the_unit_of_the_heading_before_to_the_unit_of_the_heading_after)
    h ms ns hend

/-- The rule now on file, every number of records and every kind of record. -/
theorem under_the_rule_on_file_what_two_ways_count_together_goes_with_the_unit_of_the_first_heading
    (h : Heading) (ms ns : List ((ℤ × ℤ × ℤ) × Heading)) (hend : wayEndG h ms = wayEndG h ns) :
    qmul (qmul (qconj (wayNumG (fun k => cornerNumF k.1 k.2.1 k.2.2) h ms))
          (wayNumG (fun k => cornerNumF k.1 k.2.1 k.2.2) h ns)) (headUnit h) =
      qmul (headUnit h)
        (qmul (qconj (wayNumG (fun k => cornerNumF k.1 k.2.1 k.2.2) h ms))
          (wayNumG (fun k => cornerNumF k.1 k.2.1 k.2.2) h ns)) := by
  have hc : ∀ (k : ℤ × ℤ × ℤ) (h b : Heading),
      qmul (cornerNumF k.1 k.2.1 k.2.2 h b) (headUnit h) =
        qmul (headUnit b) (cornerNumF k.1 k.2.1 k.2.2 h b) :=
    fun k h b =>
      a_corner_number_of_the_rule_on_file_carries_the_unit_of_the_heading_before_to_the_unit_of_the_heading_after
        k.1 k.2.1 k.2.2 h b
  exact
    what_two_ways_from_one_heading_to_one_heading_count_together_goes_with_the_unit_of_that_heading
      (K := ℤ × ℤ × ℤ) (fun k => cornerNumF k.1 k.2.1 k.2.2) hc h ms ns hend

/-- The two worked ways of pass 119 under six headings, written as lists of records. -/
theorem the_two_worked_ways_of_the_six_heading_rule_as_lists_of_records :
    wayNumG (fun _ : Unit => cornerNumK) .px [((), .my), ((), .mz), ((), .my)] = ⟨-2, 0, 0, 2⟩ ∧
      wayNumG (fun _ : Unit => cornerNumK) .px [((), .mz), ((), .my), ((), .my)] =
        ⟨1, -1, 1, -1⟩ ∧
      wayEndG .px [(((), Heading.my) : Unit × Heading), ((), .mz), ((), .my)] =
        wayEndG .px [(((), Heading.mz) : Unit × Heading), ((), .my), ((), .my)] := by
  decide

/-- One round of the rule now on file, written as a list of its six records. -/
theorem one_round_of_the_rule_on_file_as_a_list_of_records :
    ∀ s0 s1 s2 s4 s5 : Bool,
      wayNumG (fun k : ℤ × ℤ × ℤ => cornerNumF k.1 k.2.1 k.2.2) (headX s0)
          [((0, 1, 0), headY s1), ((0, 1, 0), headZ s2), ((1, 0, 0), headZ s2),
            ((0, 0, 1), headY s4), ((0, 0, 1), headX s5), ((1, 0, 0), headX s5)] =
        roundNum s0 s1 s2 s4 s5 := by
  intro s0 s1 s2 s4 s5
  cases s0 <;> cases s1 <;> cases s2 <;> cases s4 <;> cases s5 <;> decide +kernel

end APFPaper6.TurnRule3
