/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFMark_a_knock_of_the_modulator_read_as_signs_is_the_carriers_quarter_turn_knocking_two_together_changes_none_of_the_carriers_records_and_knocking_one_alone_changes_a_cross_term
title: A knock of the modulator, its two outputs read as signs, is the quarter turn of the carrier of two held components; a linear map of the plane that does what a knock does is that quarter turn; knocking two modulators together changes none of the carrier's records, and knocking one alone changes a cross term
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's standing word of 2026-11-26, 12:12 Pacific time ("Yes - note there for you now"); target
 T3 of THE ONE PLAN. The other seat's message 007 and note of 13:24 (information): the carrier of
 2026-11-13 is on file and the mark worlds are not joined to it.
 CONSULTED FIRST. This seat's carrier files of 2026-11-13, the three definition files read in full today
 and the statements of commonTurn_unseen, relativeTurn_rotates_cross and coordinate_space_is_carrier. This
 seat's pass 204 file on the modulator, for the statement of the quarter turn of the two outputs. The other
 seat's message 007 and note of 13:24, read in full. NOT CONSULTED: the other seat's Lean file of 13:23;
 the pull-back seat's joint pair; Paper 5's Supplement; the codebank.
status: every theorem is said of SUPPLIED data: the modulator's context of pass 204 and the readings of
 Def_APFMark_TheModulatorsTwoOutputsReadAsSigns. The carrier is supplied too. The readings as signs take
 four values only; the real plane is their span, and nothing in a mark world is a sum of two readings.
 Two modulators are a pair of states of two contexts, not one context. THE CARRIER'S RECORDS ARE THE
 CARRIER'S: no place of any mark world reads a cross term. Nothing here is derived from the declared
 inputs.
statement: PART 1. Signs. PART 2. With the ring settled a knock is the carrier's quarter turn of the two
 outputs, n knocks are n quarter turns, and the form of two readings is kept. PART 3. A linear map of
 the plane that does to two sign readings what a knock does is the quarter turn. PART 4. Two modulators:
 knocking both is the common quarter turn and changes none of the carrier's four records; knocking one
 alone is the relative quarter turn, turns the cross terms and always changes one of them; the own
 records are the constant two.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K3 or any clause of it holds.
-/
import Definitions.Def_APFMark_TheModulatorsTwoOutputsReadAsSigns
import Theorems.Thm_APFMark_Spencer_Browns_modulator_as_wires_of_one_context_a_knock_is_the_feed_back_and_four_steps_of_the_ring_and_under_a_side_held_by_its_record_the_quarter_turn_runs_on_with_no_side_changed
import Theorems.Thm_APFPaper5_K3_two_components
import Theorems.Thm_APFPaper5_K3_carrier_representation
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace APFMark.Inside

/-! ## Part 1. Signs -/

theorem the_sign_of_a_value_turned_over_is_the_sign_reversed (b : Bool) :
    signOf (!b) = -signOf b := by
  cases b <;> simp [signOf]

theorem a_sign_times_itself_is_one (b : Bool) : signOf b * signOf b = 1 := by
  cases b <;> simp [signOf]

/-! ## Part 2. A knock is the carrier's quarter turn -/

/-- With the ring settled, a knock is the quarter turn of the carrier on the two outputs read as
signs. -/
theorem with_the_ring_settled_a_knock_is_the_carriers_quarter_turn_of_the_two_outputs
    (z : St modulator) (hz : APFPaper5.K1.SideAndRing.held (readsCell z)) :
    outputsAsCoords (knockIn cellIn z) = APFPaper5.K3.coordQuarter (outputsAsCoords z) := by
  obtain ⟨_, h3, h7⟩ := with_the_ring_settled_one_knock_is_a_quarter_turn_of_the_two_outputs z hz
  unfold outputsAsCoords APFPaper5.K3.coordQuarter
  rw [h3, h7, the_sign_of_a_value_turned_over_is_the_sign_reversed]
  simp

theorem with_the_ring_settled_knocks_leave_it_settled (n : Nat) (z : St modulator)
    (hz : APFPaper5.K1.SideAndRing.held (readsCell z)) :
    APFPaper5.K1.SideAndRing.held (readsCell ((knockIn cellIn)^[n] z)) := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (with_the_ring_settled_one_knock_is_a_quarter_turn_of_the_two_outputs _ ih).1

/-- So n knocks are n quarter turns of the carrier. -/
theorem with_the_ring_settled_n_knocks_are_n_quarter_turns_of_the_carrier (n : Nat)
    (z : St modulator) (hz : APFPaper5.K1.SideAndRing.held (readsCell z)) :
    outputsAsCoords ((knockIn cellIn)^[n] z) =
      (APFPaper5.K3.coordQuarter)^[n] (outputsAsCoords z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    exact with_the_ring_settled_a_knock_is_the_carriers_quarter_turn_of_the_two_outputs _
      (with_the_ring_settled_knocks_leave_it_settled n z hz)

/-- The carrier's quarter turn has square minus one and keeps the carrier's form. Cited from the
carrier files of 2026-11-13. -/
theorem the_carriers_quarter_turn_has_square_minus_one_and_keeps_the_form :
    (∀ x : ℝ × ℝ × ℝ × ℝ, APFPaper5.K3.coordQuarter (APFPaper5.K3.coordQuarter x) = -x) ∧
      ∀ x y : ℝ × ℝ × ℝ × ℝ, APFPaper5.K3.coordCross (APFPaper5.K3.coordQuarter x)
        (APFPaper5.K3.coordQuarter y) = APFPaper5.K3.coordCross x y := by
  have h := APFPaper5.K3.coordinate_space_is_carrier
  unfold APFPaper5.K3.IsTwoComponentCarrier at h
  exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/-- So a knock keeps the carrier's form of two readings of settled modulators. -/
theorem with_the_rings_settled_a_knock_keeps_the_form_of_two_readings (z z' : St modulator)
    (hz : APFPaper5.K1.SideAndRing.held (readsCell z))
    (hz' : APFPaper5.K1.SideAndRing.held (readsCell z')) :
    APFPaper5.K3.coordCross (outputsAsCoords (knockIn cellIn z))
        (outputsAsCoords (knockIn cellIn z')) =
      APFPaper5.K3.coordCross (outputsAsCoords z) (outputsAsCoords z') := by
  rw [with_the_ring_settled_a_knock_is_the_carriers_quarter_turn_of_the_two_outputs z hz,
    with_the_ring_settled_a_knock_is_the_carriers_quarter_turn_of_the_two_outputs z' hz']
  exact the_carriers_quarter_turn_has_square_minus_one_and_keeps_the_form.2 _ _

/-! ## Part 3. The linear map is forced -/

/-- A linear map of the plane that does to two sign readings what a knock does to them is the
quarter turn. Said of the plane; no mark world has a sum of two readings. -/
theorem a_linear_map_of_the_plane_that_does_what_a_knock_does_is_the_quarter_turn
    (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) (h1 : L (1, 1) = (-1, 1)) (h2 : L (1, -1) = (1, 1)) (x y : ℝ) :
    L (x, y) = (-y, x) := by
  have e : ((x, y) : ℝ × ℝ) =
      ((x + y) / 2) • ((1, 1) : ℝ × ℝ) + ((x - y) / 2) • ((1, -1) : ℝ × ℝ) := by
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> ring
  rw [e, map_add, map_smul, map_smul, h1, h2]
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq]
  constructor <;> ring

/-! ## Part 4. Two modulators -/

/-- Knocking both of two settled modulators is the common quarter turn of the two held components. -/
theorem knocking_both_modulators_is_the_common_quarter_turn (z1 z2 : St modulator)
    (h1 : APFPaper5.K1.SideAndRing.held (readsCell z1))
    (h2 : APFPaper5.K1.SideAndRing.held (readsCell z2)) :
    twoAsHeld (knockIn cellIn z1) (knockIn cellIn z2) =
      APFPaper5.K3.commonTurn 0 1 (twoAsHeld z1 z2) := by
  obtain ⟨_, a3, a7⟩ := with_the_ring_settled_one_knock_is_a_quarter_turn_of_the_two_outputs z1 h1
  obtain ⟨_, b3, b7⟩ := with_the_ring_settled_one_knock_is_a_quarter_turn_of_the_two_outputs z2 h2
  unfold twoAsHeld APFPaper5.K3.commonTurn
  rw [a3, a7, b3, b7, the_sign_of_a_value_turned_over_is_the_sign_reversed,
    the_sign_of_a_value_turned_over_is_the_sign_reversed]
  ext <;> simp

/-- Knocking one of the two alone is the relative quarter turn. -/
theorem knocking_one_modulator_alone_is_the_relative_quarter_turn (z1 z2 : St modulator)
    (h2 : APFPaper5.K1.SideAndRing.held (readsCell z2)) :
    twoAsHeld z1 (knockIn cellIn z2) = APFPaper5.K3.relativeTurn 0 1 (twoAsHeld z1 z2) := by
  obtain ⟨_, b3, b7⟩ := with_the_ring_settled_one_knock_is_a_quarter_turn_of_the_two_outputs z2 h2
  unfold twoAsHeld APFPaper5.K3.relativeTurn
  rw [b3, b7, the_sign_of_a_value_turned_over_is_the_sign_reversed]
  ext <;> simp

/-- Knocking both changes none of the carrier's four records. -/
theorem knocking_both_modulators_changes_none_of_the_carriers_records (z1 z2 : St modulator)
    (h1 : APFPaper5.K1.SideAndRing.held (readsCell z1))
    (h2 : APFPaper5.K1.SideAndRing.held (readsCell z2)) :
    APFPaper5.K3.recA (twoAsHeld (knockIn cellIn z1) (knockIn cellIn z2)) =
        APFPaper5.K3.recA (twoAsHeld z1 z2) ∧
      APFPaper5.K3.recB (twoAsHeld (knockIn cellIn z1) (knockIn cellIn z2)) =
        APFPaper5.K3.recB (twoAsHeld z1 z2) ∧
      APFPaper5.K3.recSum (twoAsHeld (knockIn cellIn z1) (knockIn cellIn z2)) =
        APFPaper5.K3.recSum (twoAsHeld z1 z2) ∧
      APFPaper5.K3.recQuarter (twoAsHeld (knockIn cellIn z1) (knockIn cellIn z2)) =
        APFPaper5.K3.recQuarter (twoAsHeld z1 z2) := by
  rw [knocking_both_modulators_is_the_common_quarter_turn z1 z2 h1 h2]
  exact APFPaper5.K3.commonTurn_unseen 0 1 (by norm_num) _

/-- Knocking one alone turns the two cross terms into one another. -/
theorem knocking_one_modulator_alone_turns_the_cross_terms (z1 z2 : St modulator)
    (h2 : APFPaper5.K1.SideAndRing.held (readsCell z2)) :
    APFPaper5.K3.crossRe (twoAsHeld z1 (knockIn cellIn z2)) =
        APFPaper5.K3.crossIm (twoAsHeld z1 z2) ∧
      APFPaper5.K3.crossIm (twoAsHeld z1 (knockIn cellIn z2)) =
        -APFPaper5.K3.crossRe (twoAsHeld z1 z2) := by
  rw [knocking_one_modulator_alone_is_the_relative_quarter_turn z1 z2 h2]
  obtain ⟨e1, e2⟩ := APFPaper5.K3.relativeTurn_rotates_cross 0 1 (twoAsHeld z1 z2)
  rw [e1, e2]
  constructor <;> ring

/-- The two cross terms of two modulators are never both nought. -/
theorem the_cross_terms_of_two_modulators_are_never_both_nought (z1 z2 : St modulator) :
    APFPaper5.K3.crossRe (twoAsHeld z1 z2) ≠ 0 ∨ APFPaper5.K3.crossIm (twoAsHeld z1 z2) ≠ 0 := by
  have key : APFPaper5.K3.crossRe (twoAsHeld z1 z2) * APFPaper5.K3.crossRe (twoAsHeld z1 z2) +
      APFPaper5.K3.crossIm (twoAsHeld z1 z2) * APFPaper5.K3.crossIm (twoAsHeld z1 z2) = 4 := by
    unfold APFPaper5.K3.crossRe APFPaper5.K3.crossIm twoAsHeld
    have s1 := a_sign_times_itself_is_one ((readsCell z1).2 3)
    have t1 := a_sign_times_itself_is_one ((readsCell z1).2 7)
    have s2 := a_sign_times_itself_is_one ((readsCell z2).2 3)
    have t2 := a_sign_times_itself_is_one ((readsCell z2).2 7)
    have e : ∀ a b c d : ℝ, (a * c + b * d) * (a * c + b * d) + (b * c - a * d) * (b * c - a * d) =
        (a * a + b * b) * (c * c + d * d) := by
      intro a b c d
      ring
    rw [e, s1, t1, s2, t2]
    norm_num
  by_contra hn
  have hn' := not_or.mp hn
  rw [not_not.mp hn'.1, not_not.mp hn'.2] at key
  norm_num at key

/-- So knocking one modulator alone always changes a cross term of the carrier. -/
theorem knocking_one_modulator_alone_changes_a_cross_term (z1 z2 : St modulator)
    (h2 : APFPaper5.K1.SideAndRing.held (readsCell z2)) :
    APFPaper5.K3.crossRe (twoAsHeld z1 (knockIn cellIn z2)) ≠
        APFPaper5.K3.crossRe (twoAsHeld z1 z2) ∨
      APFPaper5.K3.crossIm (twoAsHeld z1 (knockIn cellIn z2)) ≠
        APFPaper5.K3.crossIm (twoAsHeld z1 z2) := by
  obtain ⟨e1, e2⟩ := knocking_one_modulator_alone_turns_the_cross_terms z1 z2 h2
  by_contra hn
  have hn' := not_or.mp hn
  have n1 := not_not.mp hn'.1
  have n2 := not_not.mp hn'.2
  rw [e1] at n1
  rw [e2] at n2
  rcases the_cross_terms_of_two_modulators_are_never_both_nought z1 z2 with h | h
  · apply h
    linarith
  · apply h
    linarith

/-- The own records of the two components are the constant two: they say nothing of the state. -/
theorem the_own_records_of_two_modulators_are_the_constant_two (z1 z2 : St modulator) :
    APFPaper5.K3.recA (twoAsHeld z1 z2) = 2 ∧ APFPaper5.K3.recB (twoAsHeld z1 z2) = 2 := by
  unfold APFPaper5.K3.recA APFPaper5.K3.recB twoAsHeld
  rw [a_sign_times_itself_is_one, a_sign_times_itself_is_one, a_sign_times_itself_is_one,
    a_sign_times_itself_is_one]
  constructor <;> norm_num

end APFMark.Inside
