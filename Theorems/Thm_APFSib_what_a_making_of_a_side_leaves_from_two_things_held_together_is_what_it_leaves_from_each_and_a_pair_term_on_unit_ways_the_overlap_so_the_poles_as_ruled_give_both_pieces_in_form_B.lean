/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-04; not gated, not reviewed)
name: APFSib_what_a_making_of_a_side_leaves_from_two_things_held_together_is_what_it_leaves_from_each_and_a_pair_term_on_unit_ways_the_overlap_so_the_poles_as_ruled_give_both_pieces_in_form_B
title: What a making of a side leaves from two things held together is what it leaves from each and a pair term;
 on unit ways the pair term is the overlap on that side's heading; so the builder's row 351 gives both pieces of
 the condition, in the form of one whole count, and a making alone reads no sign
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-04 17:26 Pacific: "Proceed", to this seat's next step
 of 17:15: to settle the two readings of a count where two ways meet by testing whether the builder's file on
 makings (row 351) already gives the second piece. A direction; not a ruling. Used as a lemma: the builder's
 row 351 (APFPaper10.ThePolesAsRuled), its statements 1 and 3, with its named hypotheses L, R0, Q and Jm.
 Rulings behind row 351, as its header records them: 19 November 05:56 HST at the two poles, 20 November
 13:28 HST. Ruling behind holding two things as a sum: 20 November 13:10 HST, numbers add where ways meet.
status: PROVED from row 351's hypotheses, which are taken here as they are taken there: (L) a making adds and
 scales over everything held; (R0) it runs exactly where it leaves something; (Q) at the pole where only the
 second component is held, side a cannot be gained whatever else is held; (Jm) it goes with the common quarter
 turn on its unit, and leaves nothing on the other side there. Statements 5 to 8 are of this seat's SUPPLIED
 tallies, read on K3's carrier by their number. Nothing is derived from the six inputs.
statement: in words.
 1. Under L, R0, Q and Jm there is one number k, not below nought, so that what the making of side a leaves
    from two things held together counts what it leaves from each alone and twice k times the sum of the
    products of their first components' parts. Whatever else is held with either.
 2. So two things a common quarter turn apart count together exactly what each counts alone.
 3. So a thing held with its reverse leaves nothing that counts.
 4. Alone, a thing, its common quarter turn and its reverse leave the same count: a making alone reads no
    sign and no quarter turn.
 5. The number of a knocked tally, on K3's carrier, is the common quarter turn of the tally's number.
 6. A unit way on the first heading has nothing in the second component and one on the second heading has
    nothing in the first; and the sum of the products of the first components' parts of two unit ways is their
    overlap where both are on the first heading, and nought otherwise.
 7. So for two unit ways, read by their numbers, the pair term at a making of side a is twice k times that.
 8. That table has the reverse turn every reading over, is kept by the common knock, is the same in either
    order, and counts nothing for a way and its knock.
 9. Control. With Q weakened to "where only the second component is held and nothing else", a making that
    reads something else held meets L, runs at the first pole, leaves nothing at the second, meets Jm, and two
    things a common quarter turn apart do not count together what each counts alone.
note: The pair term is taken of ONE whole count of two things held as a sum. Statement 4 is why it cannot be
 taken as one way's reading counted on another. That two things where ways meet are held as the sum of their
 numbers is the ruling of 13:10, not shown here. That a count where ways meet is a count of what a making
 leaves is not shown here. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFPaper10_the_poles_as_ruled_with_a_making_that_adds_and_runs_where_it_leaves_something_give_where_a_side_can_be_gained_and_with_the_quarter_turn_what_a_making_leaves
import Theorems.Thm_APFSib_the_score_of_two_tallies_of_unit_ways_summed_over_pairs_is_the_product_of_their_numbers_part_by_part_with_itself_it_is_the_weight_and_the_number_is_all_that_the_score_can_tell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace APFSib.TheMakingsPairTerm

open APFPaper10.HeldQuotients APFPaper5.K3 APFPaper6.TurnRule3 APFMark.Inside APFSib.UnitWays

/-- 1. What the making of side a leaves from two things held together. -/
theorem what_the_making_of_side_a_leaves_from_two_things_held_together_counts_each_alone_and_a_pair_term_in_their_first_components
    {F : Type*} [AddCommGroup F] [Module ℝ F]
    (M : Held2 × F → Held2 × F) (run : Held2 × F → Prop)
    (hadd : ∀ (h h' : Held2) (f f' : F),
      M (add2 h h', f + f') = (add2 (M (h, f)).1 (M (h', f')).1, (M (h, f)).2 + (M (h', f')).2))
    (hsmul : ∀ (r : ℝ) (h : Held2) (f : F), M (smul2 r h, r • f) = (smul2 r (M (h, f)).1, r • (M (h, f)).2))
    (hrun : ∀ x : Held2 × F, run x ↔ M x ≠ ((⟨0, 0, 0, 0⟩ : Held2), (0 : F)))
    (hu : ∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → run (⟨x, y, 0, 0⟩, 0))
    (hv : ∀ (x y : ℝ) (f : F), (x ≠ 0 ∨ y ≠ 0) → ¬ run (⟨0, 0, x, y⟩, f))
    (hJ : (M (⟨0, 1, 0, 0⟩, 0)).1 = commonTurn 0 1 (M (⟨1, 0, 0, 0⟩, 0)).1)
    (hB : (M (⟨1, 0, 0, 0⟩, 0)).1.b1 = 0 ∧ (M (⟨1, 0, 0, 0⟩, 0)).1.b2 = 0) :
    ∃ k : ℝ, 0 ≤ k ∧ (∀ (h : Held2) (f : F), recA (M (h, f)).1 = k * recA h) ∧
      ∀ (h h' : Held2) (f f' : F),
        recA (M (add2 h h', f + f')).1 =
          recA (M (h, f)).1 + recA (M (h', f')).1 + 2 * k * (h.a1 * h'.a1 + h.a2 * h'.a2) := by
  have hsplit := (APFPaper10.ThePolesAsRuled.side_a_can_be_gained_exactly_where_the_first_count_is_not_nought
    M run hadd hrun hu hv).1
  obtain ⟨k, hk0, hk⟩ :=
    APFPaper10.ThePolesAsRuled.the_count_a_making_of_side_a_leaves_is_one_number_times_the_first_count
      M hadd hsmul hsplit hJ hB
  refine ⟨k, hk0, fun h f => (hk h f).1, ?_⟩
  intro h h' f f'
  rw [(hk (add2 h h') (f + f')).1, (hk h f).1, (hk h' f').1]
  simp only [recA, add2]
  ring

/-- 2. Two things a common quarter turn apart count together what each counts alone. -/
theorem so_two_things_a_common_quarter_turn_apart_count_together_what_each_counts_alone
    {F : Type*} [AddCommGroup F] [Module ℝ F]
    (M : Held2 × F → Held2 × F) (run : Held2 × F → Prop)
    (hadd : ∀ (h h' : Held2) (f f' : F),
      M (add2 h h', f + f') = (add2 (M (h, f)).1 (M (h', f')).1, (M (h, f)).2 + (M (h', f')).2))
    (hsmul : ∀ (r : ℝ) (h : Held2) (f : F), M (smul2 r h, r • f) = (smul2 r (M (h, f)).1, r • (M (h, f)).2))
    (hrun : ∀ x : Held2 × F, run x ↔ M x ≠ ((⟨0, 0, 0, 0⟩ : Held2), (0 : F)))
    (hu : ∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → run (⟨x, y, 0, 0⟩, 0))
    (hv : ∀ (x y : ℝ) (f : F), (x ≠ 0 ∨ y ≠ 0) → ¬ run (⟨0, 0, x, y⟩, f))
    (hJ : (M (⟨0, 1, 0, 0⟩, 0)).1 = commonTurn 0 1 (M (⟨1, 0, 0, 0⟩, 0)).1)
    (hB : (M (⟨1, 0, 0, 0⟩, 0)).1.b1 = 0 ∧ (M (⟨1, 0, 0, 0⟩, 0)).1.b2 = 0)
    (h : Held2) (f f' : F) :
    recA (M (add2 h (commonTurn 0 1 h), f + f')).1 =
      recA (M (h, f)).1 + recA (M (commonTurn 0 1 h, f')).1 := by
  obtain ⟨k, -, -, hp⟩ :=
    what_the_making_of_side_a_leaves_from_two_things_held_together_counts_each_alone_and_a_pair_term_in_their_first_components
      M run hadd hsmul hrun hu hv hJ hB
  rw [hp]
  simp only [commonTurn]
  ring

/-- 3. A thing held with its reverse leaves nothing that counts. -/
theorem so_a_thing_held_with_its_reverse_leaves_nothing_that_counts
    {F : Type*} [AddCommGroup F] [Module ℝ F]
    (M : Held2 × F → Held2 × F) (run : Held2 × F → Prop)
    (hadd : ∀ (h h' : Held2) (f f' : F),
      M (add2 h h', f + f') = (add2 (M (h, f)).1 (M (h', f')).1, (M (h, f)).2 + (M (h', f')).2))
    (hsmul : ∀ (r : ℝ) (h : Held2) (f : F), M (smul2 r h, r • f) = (smul2 r (M (h, f)).1, r • (M (h, f)).2))
    (hrun : ∀ x : Held2 × F, run x ↔ M x ≠ ((⟨0, 0, 0, 0⟩ : Held2), (0 : F)))
    (hu : ∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → run (⟨x, y, 0, 0⟩, 0))
    (hv : ∀ (x y : ℝ) (f : F), (x ≠ 0 ∨ y ≠ 0) → ¬ run (⟨0, 0, x, y⟩, f))
    (hJ : (M (⟨0, 1, 0, 0⟩, 0)).1 = commonTurn 0 1 (M (⟨1, 0, 0, 0⟩, 0)).1)
    (hB : (M (⟨1, 0, 0, 0⟩, 0)).1.b1 = 0 ∧ (M (⟨1, 0, 0, 0⟩, 0)).1.b2 = 0)
    (h : Held2) (f f' : F) :
    recA (M (add2 h (smul2 (-1) h), f + f')).1 = 0 := by
  obtain ⟨k, -, hk, -⟩ :=
    what_the_making_of_side_a_leaves_from_two_things_held_together_counts_each_alone_and_a_pair_term_in_their_first_components
      M run hadd hsmul hrun hu hv hJ hB
  rw [hk]
  simp only [recA, add2, smul2]
  ring

/-- 4. Alone, a thing, its common quarter turn and its reverse leave the same count. -/
theorem alone_a_thing_its_common_quarter_turn_and_its_reverse_leave_the_same_count_so_a_making_alone_reads_no_sign
    {F : Type*} [AddCommGroup F] [Module ℝ F]
    (M : Held2 × F → Held2 × F) (run : Held2 × F → Prop)
    (hadd : ∀ (h h' : Held2) (f f' : F),
      M (add2 h h', f + f') = (add2 (M (h, f)).1 (M (h', f')).1, (M (h, f)).2 + (M (h', f')).2))
    (hsmul : ∀ (r : ℝ) (h : Held2) (f : F), M (smul2 r h, r • f) = (smul2 r (M (h, f)).1, r • (M (h, f)).2))
    (hrun : ∀ x : Held2 × F, run x ↔ M x ≠ ((⟨0, 0, 0, 0⟩ : Held2), (0 : F)))
    (hu : ∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → run (⟨x, y, 0, 0⟩, 0))
    (hv : ∀ (x y : ℝ) (f : F), (x ≠ 0 ∨ y ≠ 0) → ¬ run (⟨0, 0, x, y⟩, f))
    (hJ : (M (⟨0, 1, 0, 0⟩, 0)).1 = commonTurn 0 1 (M (⟨1, 0, 0, 0⟩, 0)).1)
    (hB : (M (⟨1, 0, 0, 0⟩, 0)).1.b1 = 0 ∧ (M (⟨1, 0, 0, 0⟩, 0)).1.b2 = 0)
    (h : Held2) (f f' : F) :
    recA (M (commonTurn 0 1 h, f')).1 = recA (M (h, f)).1 ∧
      recA (M (smul2 (-1) h, f')).1 = recA (M (h, f)).1 := by
  obtain ⟨k, -, hk, -⟩ :=
    what_the_making_of_side_a_leaves_from_two_things_held_together_counts_each_alone_and_a_pair_term_in_their_first_components
      M run hadd hsmul hrun hu hv hJ hB
  rw [hk, hk, hk]
  simp only [recA, commonTurn, smul2]
  constructor <;> ring

/-- 5. The number of a knocked tally, on K3's carrier, is the common quarter turn of the tally's number. -/
theorem the_number_of_a_knocked_tally_is_on_K3s_carrier_the_common_quarter_turn_of_the_tallys_number (n : Tally) :
    (⟨((numT (knockT n)).r : ℝ), ((numT (knockT n)).x : ℝ), ((numT (knockT n)).y : ℝ),
        ((numT (knockT n)).z : ℝ)⟩ : Held2) =
      commonTurn 0 1 ⟨((numT n).r : ℝ), ((numT n).x : ℝ), ((numT n).y : ℝ), ((numT n).z : ℝ)⟩ := by
  rw [APFSib.TallyThm.numT_r, APFSib.TallyThm.numT_x, APFSib.TallyThm.numT_y, APFSib.TallyThm.numT_z,
    APFSib.TallyThm.numT_r, APFSib.TallyThm.numT_x, APFSib.TallyThm.numT_y, APFSib.TallyThm.numT_z]
  simp only [knockT, commonTurn, Bool.not_true, Bool.not_false]
  apply Held2.ext <;> push_cast <;> ring

/-- 6. Unit ways sit at the two poles, and the products of their first components' parts are the overlap on
the first heading. -/
theorem a_unit_way_holds_one_component_only_and_the_products_of_two_ways_first_components_are_their_overlap_on_the_first_heading :
    (∀ w : UWay, (w.1 = true → (numU w).y = 0 ∧ (numU w).z = 0) ∧
      (w.1 = false → (numU w).r = 0 ∧ (numU w).x = 0)) ∧
    ∀ w w' : UWay, (numU w).r * (numU w').r + (numU w).x * (numU w').x =
      if w.1 = true ∧ w'.1 = true then overlapU w w' else 0 := by
  constructor
  · rintro ⟨a, b, c⟩
    cases a <;> simp [numU]
  · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩
    cases a <;> cases a' <;> simp [numU, overlapU]

/-- 7. For two unit ways read by their numbers, the pair term at a making of side a. -/
theorem so_for_two_unit_ways_the_pair_term_at_a_making_of_side_a_is_twice_k_times_their_overlap_on_the_first_heading
    {F : Type*} [AddCommGroup F] [Module ℝ F]
    (M : Held2 × F → Held2 × F) (run : Held2 × F → Prop)
    (hadd : ∀ (h h' : Held2) (f f' : F),
      M (add2 h h', f + f') = (add2 (M (h, f)).1 (M (h', f')).1, (M (h, f)).2 + (M (h', f')).2))
    (hsmul : ∀ (r : ℝ) (h : Held2) (f : F), M (smul2 r h, r • f) = (smul2 r (M (h, f)).1, r • (M (h, f)).2))
    (hrun : ∀ x : Held2 × F, run x ↔ M x ≠ ((⟨0, 0, 0, 0⟩ : Held2), (0 : F)))
    (hu : ∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → run (⟨x, y, 0, 0⟩, 0))
    (hv : ∀ (x y : ℝ) (f : F), (x ≠ 0 ∨ y ≠ 0) → ¬ run (⟨0, 0, x, y⟩, f))
    (hJ : (M (⟨0, 1, 0, 0⟩, 0)).1 = commonTurn 0 1 (M (⟨1, 0, 0, 0⟩, 0)).1)
    (hB : (M (⟨1, 0, 0, 0⟩, 0)).1.b1 = 0 ∧ (M (⟨1, 0, 0, 0⟩, 0)).1.b2 = 0) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ (w w' : UWay) (f f' : F),
      recA (M (add2 ⟨((numU w).r : ℝ), ((numU w).x : ℝ), ((numU w).y : ℝ), ((numU w).z : ℝ)⟩
          ⟨((numU w').r : ℝ), ((numU w').x : ℝ), ((numU w').y : ℝ), ((numU w').z : ℝ)⟩, f + f')).1 =
        recA (M (⟨((numU w).r : ℝ), ((numU w).x : ℝ), ((numU w).y : ℝ), ((numU w).z : ℝ)⟩, f)).1 +
        recA (M (⟨((numU w').r : ℝ), ((numU w').x : ℝ), ((numU w').y : ℝ), ((numU w').z : ℝ)⟩, f')).1 +
        2 * k * (((if w.1 = true ∧ w'.1 = true then overlapU w w' else 0 : ℤ)) : ℝ) := by
  obtain ⟨k, hk0, -, hp⟩ :=
    what_the_making_of_side_a_leaves_from_two_things_held_together_counts_each_alone_and_a_pair_term_in_their_first_components
      M run hadd hsmul hrun hu hv hJ hB
  refine ⟨k, hk0, ?_⟩
  intro w w' f f'
  rw [hp]
  have e := a_unit_way_holds_one_component_only_and_the_products_of_two_ways_first_components_are_their_overlap_on_the_first_heading.2 w w'
  have e' : ((numU w).r : ℝ) * ((numU w').r : ℝ) + ((numU w).x : ℝ) * ((numU w').x : ℝ) =
      (((if w.1 = true ∧ w'.1 = true then overlapU w w' else 0 : ℤ)) : ℝ) := by
    exact_mod_cast e
  rw [← e']

/-- 8. That table has the reverse turn every reading over, is kept by the common knock, is the same in either
order, and counts nothing for a way and its knock. -/
theorem that_table_has_the_reverse_turn_every_reading_over_is_kept_by_the_common_knock_and_counts_nothing_for_a_way_and_its_knock :
    ∀ w w' : UWay,
      (if (oppU w).1 = true ∧ w'.1 = true then overlapU (oppU w) w' else 0) =
        -(if w.1 = true ∧ w'.1 = true then overlapU w w' else 0) ∧
      (if (knockU w).1 = true ∧ (knockU w').1 = true then overlapU (knockU w) (knockU w') else 0) =
        (if w.1 = true ∧ w'.1 = true then overlapU w w' else 0) ∧
      (if w.1 = true ∧ w'.1 = true then overlapU w w' else 0) =
        (if w'.1 = true ∧ w.1 = true then overlapU w' w else 0) ∧
      (if (knockU w).1 = true ∧ w.1 = true then overlapU (knockU w) w else 0) = 0 := by
  decide

/-- 9. Control: without "whatever else is held". -/
theorem control_a_making_that_reads_something_else_held_meets_the_rest_and_two_things_a_quarter_turn_apart_do_not_count_what_each_counts_alone :
    ∃ M : Held2 × ℝ → Held2 × ℝ,
      (∀ (h h' : Held2) (f f' : ℝ),
        M (add2 h h', f + f') = (add2 (M (h, f)).1 (M (h', f')).1, (M (h, f)).2 + (M (h', f')).2)) ∧
      (∀ (r : ℝ) (h : Held2) (f : ℝ), M (smul2 r h, r • f) = (smul2 r (M (h, f)).1, r • (M (h, f)).2)) ∧
      (∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → M (⟨x, y, 0, 0⟩, 0) ≠ ((⟨0, 0, 0, 0⟩ : Held2), (0 : ℝ))) ∧
      (∀ x y : ℝ, M (⟨0, 0, x, y⟩, 0) = ((⟨0, 0, 0, 0⟩ : Held2), (0 : ℝ))) ∧
      ((M (⟨0, 1, 0, 0⟩, 0)).1 = commonTurn 0 1 (M (⟨1, 0, 0, 0⟩, 0)).1) ∧
      (∀ (h : Held2) (f : ℝ), (M (h, f)).1.b1 = 0 ∧ (M (h, f)).1.b2 = 0) ∧
      M (⟨0, 0, 1, 0⟩, 1) ≠ ((⟨0, 0, 0, 0⟩ : Held2), (0 : ℝ)) ∧
      recA (M (add2 ⟨1, 0, 0, 0⟩ (commonTurn 0 1 ⟨1, 0, 0, 0⟩), 1 + 1)).1 ≠
        recA (M (⟨1, 0, 0, 0⟩, 1)).1 + recA (M (commonTurn 0 1 ⟨1, 0, 0, 0⟩, 1)).1 := by
  refine ⟨fun p => (⟨p.1.a1 + p.2, p.1.a2, 0, 0⟩, 0), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h h' f f'
    refine Prod.ext ?_ (by simp)
    apply Held2.ext <;> simp [add2]
    ring
  · intro r h f
    refine Prod.ext ?_ (by simp)
    apply Held2.ext <;> simp [smul2]
    ring
  · intro x y hxy hM
    have h1 := congrArg (fun p : Held2 × ℝ => p.1.a1) hM
    have h2 := congrArg (fun p : Held2 × ℝ => p.1.a2) hM
    simp at h1 h2
    rcases hxy with hx | hy
    · exact hx h1
    · exact hy h2
  · intro x y
    simp
  · apply Held2.ext <;> simp [commonTurn]
  · intro h f
    simp
  · intro hM
    have h1 := congrArg (fun p : Held2 × ℝ => p.1.a1) hM
    simp at h1
  · simp only [recA, add2, commonTurn]
    norm_num

end APFSib.TheMakingsPairTerm
