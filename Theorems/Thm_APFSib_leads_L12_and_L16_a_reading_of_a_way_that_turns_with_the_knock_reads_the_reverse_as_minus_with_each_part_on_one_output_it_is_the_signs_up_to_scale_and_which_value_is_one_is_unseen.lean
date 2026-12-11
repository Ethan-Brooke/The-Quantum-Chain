/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-05; not gated, not reviewed)
name: APFSib_leads_L12_and_L16_a_reading_of_a_way_that_turns_with_the_knock_reads_the_reverse_as_minus_with_each_part_on_one_output_it_is_the_signs_up_to_scale_and_which_value_is_one_is_unseen
title: Leads L12 and L16. A reading of a unit way as a number that turns with the knock reads the reverse as
 minus; with each part on one output it is the two outputs read as signs, up to one whole scale on each
 heading; and which value reads as one is not seen by the overlap
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05 09:54 Pacific: "Proceed". A direction; not a
 ruling. Lead L12 of BASIS version 1 (the builder, 2026-12-04): "A Phase 3 target: that the modulator's two
 outputs, read as signs, are forced (call 8)". Lead L16 of this seat's half of the basis: numU and the
 builder's numOfTwo make one choice twice; "in Phase 3 it is one uniqueness question, with L12". The
 builder's definition file of 2026-11-26: "That a value is read as a sign, and which value reads as one, are
 choices." The ruling of 2026-11-19 22:39 HST, as the chain index records it: the signs of a way's number
 are held and not recorded. Call 1 (record 109, yes): a place's own distinctions are its two outputs. Call 2 (record 109,
 yes): "the quarter turn is the knock". Call 3 (record 109, yes): a held way with its sign turned counts as
 minus that way. Call 8 (record 109, yes): the context of marks at a point is two modulators, read as the
 number there. ON FILE AND USED AS LEMMAS: the builder's rows 353 and 366 and his theorem of 2026-11-26 (two
 modulators read as the number of a place; a knock of both is the turn in place by the unit); this seat's
 lemmas on the number of a tally (2026-12-01). ON FILE AND SET BESIDE THIS: for the count, the builder's
 row 386 and this seat's row 387 and hinge of 2026-11-27, which give the overlap up to scale by other routes.
status: PROVED, of SUPPLIED data: this seat's unit ways and the grid world's numbers of four whole parts. The
 conditions on a reading are named hypotheses: (H1) a way on a heading has nothing on the other heading's
 two parts, the grid world's own split; (H2) the reading of a knocked way is the turn in place by the unit
 of the way's reading; (H3) each part reads one output. Nothing is derived from the six inputs.
statement: in words. A reading gives each unit way a number of four whole parts.
 1. The turn in place by the unit, written out.
 2. The two outputs read as signs meet H1, H2 and H3, and each way has weight two.
 3. A reading that meets H2 reads the reverse of a way as minus the way's reading.
 4. A reading that meets H2 is fixed by what it reads at one way on each heading.
 5. H1 and H2 hold exactly when the reading is given by two whole numbers on each heading, in one form.
 6. H1, H3 and "the reverse reads as minus" hold exactly when each output is read as a sign, with one whole
    scale for each of the four outputs.
 7. H1, H2 and H3 hold exactly when the reading is the two outputs read as signs with one whole scale on
    each heading.
 8. With, besides, weight two at each way, each scale is one or minus one: four readings, which differ by
    which value reads as one on each heading.
 9. For every reading of statement 7, the product part by part of two ways' readings is the overlap times
    the square of the heading's scale; so for the four readings of statement 8 it is the overlap.
 10. Control. The reading by the four units meets H1 and H2, gives each way weight one, and does not meet H3.
 11. Control. The reading that gives an unmarked output one and a marked output nought meets H1 and H3, and
    does not read the reverse as minus.
 12. For two modulators: adding a first-heading way's reading and a second-heading way's, under statement 7,
    gives the builder's number of two modulators with its first two parts scaled by one number and its last
    two by the other.
note: What it shows, for leads L12 and L16. Of the two choices the builder's definition names, the first,
 that a value is read as a sign, follows from H2 alone for the way as a whole (statement 3), and from H3
 with the reverse as minus output by output (statement 6). The second, which value reads as one, is left
 open by every condition here and is not seen by the overlap (statements 8 and 9). The equal scale of a
 heading's two outputs is H2 (statement 7); the unit scale is weight two (statement 8). numU and numOfTwo
 are one choice (statements 2 and 12). WHAT IT DOES NOT SHOW. That H1, H2 or H3 hold of every reading: H2 is
 the builder's theorem for the signs and is asked here of any reading on the ground of calls 1 and 2; H3 is
 the form of the typing, and without it the same orbit is read by four units (statement 10). That the two
 headings have one scale or one choice of which value reads as one. That the grid's rule does not see the
 choice of statement 8: only the overlap is checked. No lane. No claim that the transfer is forced, that
 the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Theorems.Thm_APFPaper5_K3_a_count_on_pairs_of_ways_that_the_common_knock_keeps_and_where_the_reverse_carries_minus_the_number_reads_a_tally_only_through_its_number_so_A2_realizes_it_by_its_number
import Theorems.Thm_APFMark_two_modulators_read_as_the_number_of_a_place_of_the_grid_world_a_knock_of_both_is_its_common_turn_and_a_gain_of_a_side_keeps_one_modulator_and_drops_the_other
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace APFSib.TheOutputsReadAsSigns

open APFPaper6.TurnRule3 APFMark.Inside APFSib.UnitWays APFPaper5.K3.CountsReadOnlyTheNumber

/-- **1. The turn in place by the unit, written out.** -/
theorem the_turn_in_place_by_the_unit_written_out (q : Num4) :
    turnInPlace ⟨0, 1, 0, 0⟩ q = ⟨-q.x, q.r, -q.z, q.y⟩ := by
  ext <;> simp [turnInPlace, qmul]

/-- **2. The two outputs read as signs meet H1, H2 and H3, and each way has weight two.** -/
theorem the_two_outputs_read_as_signs_meet_the_three_conditions_and_each_way_has_weight_two :
    ((∀ a b, (numU (true, a, b)).y = 0 ∧ (numU (true, a, b)).z = 0) ∧
      (∀ a b, (numU (false, a, b)).r = 0 ∧ (numU (false, a, b)).x = 0)) ∧
    (∀ w, numU (knockU w) = turnInPlace ⟨0, 1, 0, 0⟩ (numU w)) ∧
    ((∀ a b b', (numU (true, a, b)).r = (numU (true, a, b')).r) ∧
      (∀ a a' b, (numU (true, a, b)).x = (numU (true, a', b)).x) ∧
      (∀ a b b', (numU (false, a, b)).y = (numU (false, a, b')).y) ∧
      (∀ a a' b, (numU (false, a, b)).z = (numU (false, a', b)).z)) ∧
    (∀ w, weight (numU w) = 2) := by
  refine ⟨⟨fun a b => ⟨rfl, rfl⟩, fun a b => ⟨rfl, rfl⟩⟩, ?_, ⟨fun a b b' => rfl, fun a a' b => rfl,
    fun a b b' => rfl, fun a a' b => rfl⟩, ?_⟩
  · intro w
    obtain ⟨h, a, b⟩ := w
    rw [the_turn_in_place_by_the_unit_written_out]
    cases h <;> cases a <;> cases b <;> ext <;> simp [numU, knockU, signZ]
  · intro w
    obtain ⟨h, a, b⟩ := w
    cases h <;> cases a <;> cases b <;> simp [numU, weight, signZ]

/-- **3. A reading that turns with the knock reads the reverse of a way as minus the way's reading.** -/
theorem a_reading_that_turns_with_the_knock_reads_the_reverse_as_minus (ν : UWay → Num4)
    (h2 : ∀ w, ν (knockU w) = turnInPlace ⟨0, 1, 0, 0⟩ (ν w)) (w : UWay) :
    ν (oppU w) = ⟨-(ν w).r, -(ν w).x, -(ν w).y, -(ν w).z⟩ := by
  rw [← the_knock_done_twice_is_the_reverse, h2, h2, the_turn_in_place_by_the_unit_written_out,
    the_turn_in_place_by_the_unit_written_out]

/-- **4. A reading that turns with the knock is fixed by what it reads at one way on each heading.** -/
theorem a_reading_that_turns_with_the_knock_is_fixed_by_what_it_reads_at_one_way_on_each_heading
    (ν ν' : UWay → Num4)
    (h2 : ∀ w, ν (knockU w) = turnInPlace ⟨0, 1, 0, 0⟩ (ν w))
    (h2' : ∀ w, ν' (knockU w) = turnInPlace ⟨0, 1, 0, 0⟩ (ν' w))
    (hT : ν (true, false, false) = ν' (true, false, false))
    (hF : ν (false, false, false) = ν' (false, false, false)) : ν = ν' := by
  have base : ∀ h : Bool, ν (h, false, false) = ν' (h, false, false) := by
    intro h
    cases h
    · exact hF
    · exact hT
  have k1 : ∀ h : Bool, ν (h, true, false) = ν' (h, true, false) := by
    intro h
    have e1 : ν (h, true, false) = turnInPlace ⟨0, 1, 0, 0⟩ (ν (h, false, false)) := h2 (h, false, false)
    have e2 : ν' (h, true, false) = turnInPlace ⟨0, 1, 0, 0⟩ (ν' (h, false, false)) := h2' (h, false, false)
    rw [e1, e2, base]
  have k2 : ∀ h : Bool, ν (h, true, true) = ν' (h, true, true) := by
    intro h
    have e1 : ν (h, true, true) = turnInPlace ⟨0, 1, 0, 0⟩ (ν (h, true, false)) := h2 (h, true, false)
    have e2 : ν' (h, true, true) = turnInPlace ⟨0, 1, 0, 0⟩ (ν' (h, true, false)) := h2' (h, true, false)
    rw [e1, e2, k1]
  have k3 : ∀ h : Bool, ν (h, false, true) = ν' (h, false, true) := by
    intro h
    have e1 : ν (h, false, true) = turnInPlace ⟨0, 1, 0, 0⟩ (ν (h, true, true)) := h2 (h, true, true)
    have e2 : ν' (h, false, true) = turnInPlace ⟨0, 1, 0, 0⟩ (ν' (h, true, true)) := h2' (h, true, true)
    rw [e1, e2, k2]
  funext w
  obtain ⟨h, a, b⟩ := w
  cases a <;> cases b
  · exact base h
  · exact k3 h
  · exact k1 h
  · exact k2 h

/-- **5. H1 and H2 hold exactly when the reading is given by two whole numbers on each heading.** -/
theorem a_reading_keeps_to_its_heading_and_turns_with_the_knock_exactly_when_two_whole_numbers_on_each_heading_give_it
    (ν : UWay → Num4) :
    (((∀ a b, (ν (true, a, b)).y = 0 ∧ (ν (true, a, b)).z = 0) ∧
        (∀ a b, (ν (false, a, b)).r = 0 ∧ (ν (false, a, b)).x = 0)) ∧
      (∀ w, ν (knockU w) = turnInPlace ⟨0, 1, 0, 0⟩ (ν w))) ↔
    ∃ p q p' q' : ℤ, ∀ a b : Bool,
      ν (true, a, b) = ⟨signZ a * (if a = b then p else q), signZ b * (if a = b then q else p), 0, 0⟩ ∧
      ν (false, a, b) = ⟨0, 0, signZ a * (if a = b then p' else q'), signZ b * (if a = b then q' else p')⟩ := by
  constructor
  · rintro ⟨⟨h1t, h1f⟩, h2⟩
    have e1 : ∀ h : Bool, ν (h, true, false) = turnInPlace ⟨0, 1, 0, 0⟩ (ν (h, false, false)) :=
      fun h => h2 (h, false, false)
    have e2 : ∀ h : Bool, ν (h, true, true) = turnInPlace ⟨0, 1, 0, 0⟩ (ν (h, true, false)) :=
      fun h => h2 (h, true, false)
    have e3 : ∀ h : Bool, ν (h, false, true) = turnInPlace ⟨0, 1, 0, 0⟩ (ν (h, true, true)) :=
      fun h => h2 (h, true, true)
    have bT : ν (true, false, false) = ⟨(ν (true, false, false)).r, (ν (true, false, false)).x, 0, 0⟩ := by
      ext
      · rfl
      · rfl
      · exact (h1t false false).1
      · exact (h1t false false).2
    have bF : ν (false, false, false) = ⟨0, 0, (ν (false, false, false)).y, (ν (false, false, false)).z⟩ := by
      ext
      · exact (h1f false false).1
      · exact (h1f false false).2
      · rfl
      · rfl
    refine ⟨(ν (true, false, false)).r, (ν (true, false, false)).x, (ν (false, false, false)).y,
      (ν (false, false, false)).z, ?_⟩
    intro a b
    constructor
    · cases a <;> cases b
      · rw [bT]; ext <;> simp [signZ]
      · rw [e3 true, e2 true, e1 true, bT]
        simp only [the_turn_in_place_by_the_unit_written_out]
        ext <;> simp [signZ]
      · rw [e1 true, bT]
        simp only [the_turn_in_place_by_the_unit_written_out]
        ext <;> simp [signZ]
      · rw [e2 true, e1 true, bT]
        simp only [the_turn_in_place_by_the_unit_written_out]
        ext <;> simp [signZ]
    · cases a <;> cases b
      · rw [bF]; ext <;> simp [signZ]
      · rw [e3 false, e2 false, e1 false, bF]
        simp only [the_turn_in_place_by_the_unit_written_out]
        ext <;> simp [signZ]
      · rw [e1 false, bF]
        simp only [the_turn_in_place_by_the_unit_written_out]
        ext <;> simp [signZ]
      · rw [e2 false, e1 false, bF]
        simp only [the_turn_in_place_by_the_unit_written_out]
        ext <;> simp [signZ]
  · rintro ⟨p, q, p', q', hν⟩
    refine ⟨⟨fun a b => ?_, fun a b => ?_⟩, ?_⟩
    · rw [(hν a b).1]
      exact ⟨rfl, rfl⟩
    · rw [(hν a b).2]
      exact ⟨rfl, rfl⟩
    · intro w
      obtain ⟨h, a, b⟩ := w
      rw [the_turn_in_place_by_the_unit_written_out]
      cases h <;> cases a <;> cases b <;>
        first
          | (rw [show knockU (false, false, false) = (false, true, false) from rfl, (hν true false).2,
              (hν false false).2]; ext <;> simp [signZ])
          | (rw [show knockU (false, false, true) = (false, false, false) from rfl, (hν false false).2,
              (hν false true).2]; ext <;> simp [signZ])
          | (rw [show knockU (false, true, false) = (false, true, true) from rfl, (hν true true).2,
              (hν true false).2]; ext <;> simp [signZ])
          | (rw [show knockU (false, true, true) = (false, false, true) from rfl, (hν false true).2,
              (hν true true).2]; ext <;> simp [signZ])
          | (rw [show knockU (true, false, false) = (true, true, false) from rfl, (hν true false).1,
              (hν false false).1]; ext <;> simp [signZ])
          | (rw [show knockU (true, false, true) = (true, false, false) from rfl, (hν false false).1,
              (hν false true).1]; ext <;> simp [signZ])
          | (rw [show knockU (true, true, false) = (true, true, true) from rfl, (hν true true).1,
              (hν true false).1]; ext <;> simp [signZ])
          | (rw [show knockU (true, true, true) = (true, false, true) from rfl, (hν false true).1,
              (hν true true).1]; ext <;> simp [signZ])

/-- **6. H1, H3 and "the reverse reads as minus" hold exactly when each output is read as a sign, with one
whole scale for each of the four outputs.** -/
theorem with_each_part_on_one_output_and_the_reverse_read_as_minus_each_output_is_read_as_a_sign_with_a_scale_of_its_own
    (ν : UWay → Num4) :
    (((∀ a b, (ν (true, a, b)).y = 0 ∧ (ν (true, a, b)).z = 0) ∧
        (∀ a b, (ν (false, a, b)).r = 0 ∧ (ν (false, a, b)).x = 0)) ∧
      ((∀ a b b', (ν (true, a, b)).r = (ν (true, a, b')).r) ∧
        (∀ a a' b, (ν (true, a, b)).x = (ν (true, a', b)).x) ∧
        (∀ a b b', (ν (false, a, b)).y = (ν (false, a, b')).y) ∧
        (∀ a a' b, (ν (false, a, b)).z = (ν (false, a', b)).z)) ∧
      (∀ w, ν (oppU w) = ⟨-(ν w).r, -(ν w).x, -(ν w).y, -(ν w).z⟩)) ↔
    ∃ c1 c2 d1 d2 : ℤ, ∀ a b : Bool,
      ν (true, a, b) = ⟨c1 * signZ a, c2 * signZ b, 0, 0⟩ ∧
      ν (false, a, b) = ⟨0, 0, d1 * signZ a, d2 * signZ b⟩ := by
  constructor
  · rintro ⟨⟨h1t, h1f⟩, ⟨h3r, h3x, h3y, h3z⟩, hrev⟩
    have oT : ν (true, true, true) = ⟨-(ν (true, false, false)).r, -(ν (true, false, false)).x,
        -(ν (true, false, false)).y, -(ν (true, false, false)).z⟩ := hrev (true, false, false)
    have oF : ν (false, true, true) = ⟨-(ν (false, false, false)).r, -(ν (false, false, false)).x,
        -(ν (false, false, false)).y, -(ν (false, false, false)).z⟩ := hrev (false, false, false)
    have rT : (ν (true, true, true)).r = -(ν (true, false, false)).r := by rw [oT]
    have xT : (ν (true, true, true)).x = -(ν (true, false, false)).x := by rw [oT]
    have yF : (ν (false, true, true)).y = -(ν (false, false, false)).y := by rw [oF]
    have zF : (ν (false, true, true)).z = -(ν (false, false, false)).z := by rw [oF]
    refine ⟨(ν (true, false, false)).r, (ν (true, false, false)).x, (ν (false, false, false)).y,
      (ν (false, false, false)).z, ?_⟩
    intro a b
    constructor
    · ext
      · show (ν (true, a, b)).r = (ν (true, false, false)).r * signZ a
        rw [h3r a b false]
        cases a
        · simp [signZ]
        · rw [h3r true false true, rT]
          simp [signZ]
      · show (ν (true, a, b)).x = (ν (true, false, false)).x * signZ b
        rw [h3x a false b]
        cases b
        · simp [signZ]
        · rw [h3x false true true, xT]
          simp [signZ]
      · exact (h1t a b).1
      · exact (h1t a b).2
    · ext
      · exact (h1f a b).1
      · exact (h1f a b).2
      · show (ν (false, a, b)).y = (ν (false, false, false)).y * signZ a
        rw [h3y a b false]
        cases a
        · simp [signZ]
        · rw [h3y true false true, yF]
          simp [signZ]
      · show (ν (false, a, b)).z = (ν (false, false, false)).z * signZ b
        rw [h3z a false b]
        cases b
        · simp [signZ]
        · rw [h3z false true true, zF]
          simp [signZ]
  · rintro ⟨c1, c2, d1, d2, hν⟩
    refine ⟨⟨fun a b => ?_, fun a b => ?_⟩, ⟨fun a b b' => ?_, fun a a' b => ?_, fun a b b' => ?_,
      fun a a' b => ?_⟩, ?_⟩
    · rw [(hν a b).1]
      exact ⟨rfl, rfl⟩
    · rw [(hν a b).2]
      exact ⟨rfl, rfl⟩
    · rw [(hν a b).1, (hν a b').1]
    · rw [(hν a b).1, (hν a' b).1]
    · rw [(hν a b).2, (hν a b').2]
    · rw [(hν a b).2, (hν a' b).2]
    · intro w
      obtain ⟨h, a, b⟩ := w
      cases h
      · show ν (false, !a, !b) = _
        rw [(hν (!a) (!b)).2, (hν a b).2]
        ext <;> cases a <;> cases b <;> simp [signZ]
      · show ν (true, !a, !b) = _
        rw [(hν (!a) (!b)).1, (hν a b).1]
        ext <;> cases a <;> cases b <;> simp [signZ]

/-- **7. H1, H2 and H3 hold exactly when the reading is the two outputs read as signs with one whole scale
on each heading.** -/
theorem with_each_part_on_one_output_a_reading_that_turns_with_the_knock_is_the_signs_with_one_whole_scale_on_each_heading
    (ν : UWay → Num4) :
    (((∀ a b, (ν (true, a, b)).y = 0 ∧ (ν (true, a, b)).z = 0) ∧
        (∀ a b, (ν (false, a, b)).r = 0 ∧ (ν (false, a, b)).x = 0)) ∧
      (∀ w, ν (knockU w) = turnInPlace ⟨0, 1, 0, 0⟩ (ν w)) ∧
      ((∀ a b b', (ν (true, a, b)).r = (ν (true, a, b')).r) ∧
        (∀ a a' b, (ν (true, a, b)).x = (ν (true, a', b)).x) ∧
        (∀ a b b', (ν (false, a, b)).y = (ν (false, a, b')).y) ∧
        (∀ a a' b, (ν (false, a, b)).z = (ν (false, a', b)).z))) ↔
    ∃ c d : ℤ, ∀ a b : Bool,
      ν (true, a, b) = ⟨c * signZ a, c * signZ b, 0, 0⟩ ∧
      ν (false, a, b) = ⟨0, 0, d * signZ a, d * signZ b⟩ := by
  constructor
  · rintro ⟨h1, h2, ⟨h3r, _, h3y, _⟩⟩
    obtain ⟨p, q, p', q', hν⟩ :=
      (a_reading_keeps_to_its_heading_and_turns_with_the_knock_exactly_when_two_whole_numbers_on_each_heading_give_it
        ν).1 ⟨h1, h2⟩
    have epq : p = q := by
      have e := h3r false false true
      rw [(hν false false).1, (hν false true).1] at e
      simpa [signZ] using e
    have epq' : p' = q' := by
      have e := h3y false false true
      rw [(hν false false).2, (hν false true).2] at e
      simpa [signZ] using e
    subst epq
    subst epq'
    refine ⟨p, p', fun a b => ⟨?_, ?_⟩⟩
    · rw [(hν a b).1]
      ext <;> simp [mul_comm]
    · rw [(hν a b).2]
      ext <;> simp [mul_comm]
  · rintro ⟨c, d, hν⟩
    have h12 :=
      (a_reading_keeps_to_its_heading_and_turns_with_the_knock_exactly_when_two_whole_numbers_on_each_heading_give_it
        ν).2 ⟨c, c, d, d, fun a b => by
          rw [(hν a b).1, (hν a b).2]
          constructor <;> ext <;> simp [mul_comm]⟩
    refine ⟨h12.1, h12.2, fun a b b' => ?_, fun a a' b => ?_, fun a b b' => ?_, fun a a' b => ?_⟩
    · rw [(hν a b).1, (hν a b').1]
    · rw [(hν a b).1, (hν a' b).1]
    · rw [(hν a b).2, (hν a b').2]
    · rw [(hν a b).2, (hν a' b).2]

/-- **8. With weight two at each way besides, each scale is one or minus one.** -/
theorem with_weight_two_at_each_way_besides_each_scale_is_one_or_minus_one (ν : UWay → Num4) :
    ((∃ c d : ℤ, ∀ a b : Bool,
        ν (true, a, b) = ⟨c * signZ a, c * signZ b, 0, 0⟩ ∧
        ν (false, a, b) = ⟨0, 0, d * signZ a, d * signZ b⟩) ∧
      (∀ w, weight (ν w) = 2)) ↔
    ∃ c d : ℤ, (c = 1 ∨ c = -1) ∧ (d = 1 ∨ d = -1) ∧ ∀ a b : Bool,
      ν (true, a, b) = ⟨c * signZ a, c * signZ b, 0, 0⟩ ∧
      ν (false, a, b) = ⟨0, 0, d * signZ a, d * signZ b⟩ := by
  constructor
  · rintro ⟨⟨c, d, hν⟩, hw⟩
    have wc := hw (true, false, false)
    have wd := hw (false, false, false)
    rw [(hν false false).1] at wc
    rw [(hν false false).2] at wd
    simp [weight, signZ] at wc wd
    have hc : (c - 1) * (c + 1) = 0 := by nlinarith
    have hd : (d - 1) * (d + 1) = 0 := by nlinarith
    refine ⟨c, d, ?_, ?_, hν⟩
    · rcases mul_eq_zero.1 hc with h | h
      · left; linarith
      · right; linarith
    · rcases mul_eq_zero.1 hd with h | h
      · left; linarith
      · right; linarith
  · rintro ⟨c, d, hc, hd, hν⟩
    refine ⟨⟨c, d, hν⟩, ?_⟩
    intro w
    obtain ⟨h, a, b⟩ := w
    cases h
    · rw [(hν a b).2]
      rcases hd with rfl | rfl <;> cases a <;> cases b <;> simp [weight, signZ]
    · rw [(hν a b).1]
      rcases hc with rfl | rfl <;> cases a <;> cases b <;> simp [weight, signZ]

/-- **9. The product part by part of two ways' readings is the overlap times the square of the heading's
scale; with scales of one or minus one it is the overlap.** -/
theorem the_product_part_by_part_of_two_ways_readings_is_the_overlap_times_the_square_of_the_headings_scale
    (ν : UWay → Num4) (c d : ℤ)
    (hν : ∀ a b : Bool, ν (true, a, b) = ⟨c * signZ a, c * signZ b, 0, 0⟩ ∧
      ν (false, a, b) = ⟨0, 0, d * signZ a, d * signZ b⟩) :
    (∀ w w' : UWay, (ν w).r * (ν w').r + (ν w).x * (ν w').x + (ν w).y * (ν w').y + (ν w).z * (ν w').z =
      (if w.1 then c * c else d * d) * overlapU w w') ∧
    ((c = 1 ∨ c = -1) → (d = 1 ∨ d = -1) →
      ∀ w w' : UWay, (ν w).r * (ν w').r + (ν w).x * (ν w').x + (ν w).y * (ν w').y + (ν w).z * (ν w').z =
        overlapU w w') := by
  have main : ∀ w w' : UWay,
      (ν w).r * (ν w').r + (ν w).x * (ν w').x + (ν w).y * (ν w').y + (ν w).z * (ν w').z =
        (if w.1 then c * c else d * d) * overlapU w w' := by
    intro w w'
    obtain ⟨h, a, b⟩ := w
    obtain ⟨h', a', b'⟩ := w'
    cases h <;> cases h'
    · rw [(hν a b).2, (hν a' b').2]
      simp [overlapU]
      ring
    · rw [(hν a b).2, (hν a' b').1]
      simp [overlapU]
    · rw [(hν a b).1, (hν a' b').2]
      simp [overlapU]
    · rw [(hν a b).1, (hν a' b').1]
      simp [overlapU]
      ring
  refine ⟨main, fun hc hd w w' => ?_⟩
  rw [main]
  have c2 : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
  have d2 : d * d = 1 := by rcases hd with rfl | rfl <;> norm_num
  rw [c2, d2]
  simp

/-- **10. Control. The reading by the four units meets H1 and H2, gives each way weight one, and does not
meet H3.** -/
theorem control_the_reading_by_the_four_units_turns_with_the_knock_and_does_not_put_each_part_on_one_output :
    ∃ ν : UWay → Num4,
      ((∀ a b, (ν (true, a, b)).y = 0 ∧ (ν (true, a, b)).z = 0) ∧
        (∀ a b, (ν (false, a, b)).r = 0 ∧ (ν (false, a, b)).x = 0)) ∧
      (∀ w, ν (knockU w) = turnInPlace ⟨0, 1, 0, 0⟩ (ν w)) ∧
      (∀ w, weight (ν w) = 1) ∧
      (ν (true, false, false)).r ≠ (ν (true, false, true)).r := by
  refine ⟨fun w => if w.1
      then ⟨signZ w.2.1 * (if w.2.1 = w.2.2 then 1 else 0), signZ w.2.2 * (if w.2.1 = w.2.2 then 0 else 1), 0, 0⟩
      else ⟨0, 0, signZ w.2.1 * (if w.2.1 = w.2.2 then 1 else 0),
        signZ w.2.2 * (if w.2.1 = w.2.2 then 0 else 1)⟩, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun a b => ⟨rfl, rfl⟩, fun a b => ⟨rfl, rfl⟩⟩
  · intro w
    obtain ⟨h, a, b⟩ := w
    rw [the_turn_in_place_by_the_unit_written_out]
    cases h <;> cases a <;> cases b <;> ext <;> simp [knockU, signZ]
  · intro w
    obtain ⟨h, a, b⟩ := w
    cases h <;> cases a <;> cases b <;> simp [weight, signZ]
  · simp [signZ]

/-- **11. Control. The reading that gives an unmarked output one and a marked output nought meets H1 and H3,
and does not read the reverse as minus.** -/
theorem control_the_reading_of_an_unmarked_output_as_one_and_a_marked_as_nought_does_not_read_the_reverse_as_minus :
    ∃ ν : UWay → Num4,
      ((∀ a b, (ν (true, a, b)).y = 0 ∧ (ν (true, a, b)).z = 0) ∧
        (∀ a b, (ν (false, a, b)).r = 0 ∧ (ν (false, a, b)).x = 0)) ∧
      ((∀ a b b', (ν (true, a, b)).r = (ν (true, a, b')).r) ∧
        (∀ a a' b, (ν (true, a, b)).x = (ν (true, a', b)).x) ∧
        (∀ a b b', (ν (false, a, b)).y = (ν (false, a, b')).y) ∧
        (∀ a a' b, (ν (false, a, b)).z = (ν (false, a', b)).z)) ∧
      (ν (oppU (true, false, false))).r ≠ -(ν (true, false, false)).r := by
  refine ⟨fun w => if w.1
      then ⟨if w.2.1 then 0 else 1, if w.2.2 then 0 else 1, 0, 0⟩
      else ⟨0, 0, if w.2.1 then 0 else 1, if w.2.2 then 0 else 1⟩, ?_, ?_, ?_⟩
  · exact ⟨fun a b => ⟨rfl, rfl⟩, fun a b => ⟨rfl, rfl⟩⟩
  · exact ⟨fun a b b' => rfl, fun a a' b => rfl, fun a b b' => rfl, fun a a' b => rfl⟩
  · simp [oppU]

/-- **12. For two modulators: adding a first-heading way's reading and a second-heading way's gives the
builder's number of two modulators, its first two parts scaled by one number and its last two by the
other.** -/
theorem for_two_modulators_the_two_ways_readings_added_are_the_builders_number_scaled_on_each_heading
    (ν : UWay → Num4) (c d : ℤ)
    (hν : ∀ a b : Bool, ν (true, a, b) = ⟨c * signZ a, c * signZ b, 0, 0⟩ ∧
      ν (false, a, b) = ⟨0, 0, d * signZ a, d * signZ b⟩)
    (z1 z2 : St modulator) :
    (ν (true, (readsCell z1).2 3, (readsCell z1).2 7)).r + (ν (false, (readsCell z2).2 3, (readsCell z2).2 7)).r =
        c * (numOfTwo z1 z2).r ∧
      (ν (true, (readsCell z1).2 3, (readsCell z1).2 7)).x + (ν (false, (readsCell z2).2 3, (readsCell z2).2 7)).x =
        c * (numOfTwo z1 z2).x ∧
      (ν (true, (readsCell z1).2 3, (readsCell z1).2 7)).y + (ν (false, (readsCell z2).2 3, (readsCell z2).2 7)).y =
        d * (numOfTwo z1 z2).y ∧
      (ν (true, (readsCell z1).2 3, (readsCell z1).2 7)).z + (ν (false, (readsCell z2).2 3, (readsCell z2).2 7)).z =
        d * (numOfTwo z1 z2).z := by
  rw [(hν _ _).1, (hν _ _).2]
  simp [numOfTwo]

end APFSib.TheOutputsReadAsSigns
