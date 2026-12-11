/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-04; not gated, not reviewed)
name: APFSib_with_two_modulators_four_outputs_on_the_list_in_the_world_of_marks_each_is_party_to_its_own_record_and_no_other_so_K1s_score_is_one_cost_times_one_by_the_worlds_supplied_clause
title: With the two modulators' four outputs on the list in the world of marks, each is party to its own record
 and to no other; so K1's score is the one cost times one, by the world's supplied clause
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-04 23:20 Pacific: "Proceed", to this seat's next step
 of 22:36: to try to get the sentence "an output is party to no record but its own" by math and not by a
 ruling. A direction; not a ruling. Definitions: this seat's context of the same day (the outputs on the
 list). Used as lemmas: the builder's file of 2026-11-26 on the world of marks with anything inside
 (the_score_of_a_family_of_distinct_distinctions, a_member_is_party_to_its_own_record_and_to_no_other,
 the_distinctions_of_the_places_are_distinct); this seat's hinge of 2026-11-27 and its row 391.
 ON FILE BEFORE THIS: statements 4 to 6 are the builder's theorems of 2026-11-26 said of four distinctions and
 carried to the hinge and the tally; they are not new mathematics. What is added is the context that lists
 the outputs (statements 1 to 3 and 7) and the tie to the count.
status: PROVED, of SUPPLIED data: the builder's world of marks with anything inside, and this seat's context
 in it. Nothing is derived from the six inputs. The sentence holds here because of one clause the world
 supplies, typed in its definition suff: a distinction needs the record of its own place and no other
 (statement 9). That clause is the builder's typing choice of 2026-11-26 and is not ruled. A world that also
 charged for a link's record, as the ruling of 2026-11-28 18:41 allows, is not this world.
statement: in words.
 1. In the context, the side of each output's place is: its own cell marked, or its output cell marked.
 2. The two marks' sides are as in the builder's context of two modulators underneath.
 3. Where nothing is at the four outputs' own cells, their four sides read as signs are the number of the
    place, as the builder's numOfTwo reads the two modulators underneath.
 4. In any context of the world of marks, K1's ruled score of any four distinct distinctions, every record at
    one cost, is that cost for a distinction with itself and nought for two.
 5. So it meets the hinge's four conditions at that cost, with none supposed.
 6. So a count read through it on two ways' numbers is that cost times their overlap.
 7. The four outputs' distinctions are distinct. So statements 4 to 6 hold of them, and each is party to its
    own record and to no other.
 8. A wire that redraws every listed cell as it is leaves every own cell as it was: it keeps no mark there
    and removes none.
 9. The world's clause, by its definition: a distinction's record is sufficient for it exactly when the
    record of its own place is there.
 10. The step of the first modulator's ring, as a wire of this context, is the builder's step on the state
    underneath, and it leaves every own cell as it was.
 11. Yet it can change the side of the first output's place. So in the world of marks in word form, where a
    wire keeps the record of each place whose side it can change, it keeps that output's record.
 12. Where an output's own cell is marked, its place's side reads marked whatever is redrawn off the list.
note: What it shows. Once the outputs are places of a context of the world of marks, "an output is party to no
 record but its own" is a theorem of that world, and the count of record 110 is the one cost times the
 overlap there. It is a theorem of a supplied world, by a supplied clause; it is not forced from the six.
 AND THE PRICE, statements 10 to 12. In the builder's context no place reads a ring, and his theorem of
 2026-11-28 has a step of a ring change no side and keep no record. With the outputs on the list a step of
 the ring changes a listed side wherever nothing is at that output's own cell. By the typing of the world in
 word form (2026-11-26: a wire keeps the record of each place whose side it can change; the builder's choice,
 not ruled) the step then keeps that output's record: the turn is billed there. B06's last sentence, read
 narrow as the author ruled on 2026-11-28 11:26 (what is recorded is the distinctions whose record is kept),
 is not broken by the step: statement 12. So what the listing strains is that typing choice and not the
 input. The like is on file for the mark's own place (this seat, 2026-11-28: a place whose record is not
 drawn re-enters, and the re-entry keeps that record). What a wire keeps is the builder's definition and is
 not changed here. No
 lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TwoModulatorsInOneContextWithTheirFourOutputsOnTheListEachAPlaceThatReadsItsOutputCellAndTheBuildersContextUnderneath
import Definitions.Def_APFMark_TwoModulatorsReadAsTheNumberOfAPlaceOfTheGridWorld
import Definitions.Def_APFMark_TheWorldOfMarksWithWordsOfWiresAndReadings
import Theorems.Thm_APFMark_in_the_world_of_marks_with_anything_inside_a_family_is_counted_just_when_its_distinctions_are_distinct_K1_holds_of_it_and_its_score_is_a_records_cost_on_the_diagonal_nought_off_it
import Theorems.Thm_APFSib_K1s_ruled_table_of_four_outputs_each_with_one_record_of_its_own_at_one_cost_is_nought_across_headings_with_one_number_so_the_hinges_two_assumed_conditions_hold_of_own_records

set_option autoImplicit false

namespace APFSib.TheOutputsOnTheList

open LawsOfForm APFMark.Inside APFSib.OutputsOnTheList APFSib.Score APFSib.UnitWays APFSib.K1sTableOfOwnRecords

/-- **1. The side of each output's place is its own cell marked, or its output cell marked.** -/
theorem the_side_of_each_outputs_place_is_its_own_cell_marked_or_its_output_cell_marked
    (z : St twoModulatorsWithOutputsListed) :
    sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (2 : Fin 6) z =
        (value (z.1 (2 : Fin 6)) || value (z.2 (4 : Fin 18))) ∧
      sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (3 : Fin 6) z =
        (value (z.1 (3 : Fin 6)) || value (z.2 (8 : Fin 18))) ∧
      sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (4 : Fin 6) z =
        (value (z.1 (4 : Fin 6)) || value (z.2 (13 : Fin 18))) ∧
      sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (5 : Fin 6) z =
        (value (z.1 (5 : Fin 6)) || value (z.2 (17 : Fin 18))) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [sideAt, cellReads, twoModulatorsWithOutputsListed, listedContent, eval]

/-- **2. The two marks' sides are as in the builder's context of two modulators underneath.** -/
theorem the_two_marks_sides_are_as_in_the_builders_context_underneath
    (z : St twoModulatorsWithOutputsListed) :
    sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (0 : Fin 6) z =
        sideAt twoModulators.dims twoModulators.content (0 : Fin 2) (underneath z) ∧
      sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (1 : Fin 6) z =
        sideAt twoModulators.dims twoModulators.content (1 : Fin 2) (underneath z) := by
  constructor <;>
    simp [sideAt, cellReads, twoModulatorsWithOutputsListed, listedContent, twoModulators, underneath, eval]

/-- **3. Where nothing is at the outputs' own cells, their four sides read as signs are the number of the
place, as the builder's `numOfTwo` reads the two modulators underneath.** -/
theorem where_nothing_is_at_the_outputs_own_cells_their_sides_as_signs_are_the_number_of_the_place
    (z : St twoModulatorsWithOutputsListed) (h2 : value (z.1 (2 : Fin 6)) = false)
    (h3 : value (z.1 (3 : Fin 6)) = false) (h4 : value (z.1 (4 : Fin 6)) = false)
    (h5 : value (z.1 (5 : Fin 6)) = false) :
    numOfTwo (firstOf (underneath z)) (secondOf (underneath z)) =
      ⟨signZ (sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (2 : Fin 6) z),
        signZ (sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (3 : Fin 6) z),
        signZ (sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (4 : Fin 6) z),
        signZ (sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (5 : Fin 6) z)⟩ := by
  obtain ⟨e2, e3, e4, e5⟩ := the_side_of_each_outputs_place_is_its_own_cell_marked_or_its_output_cell_marked z
  rw [e2, e3, e4, e5, h2, h3, h4, h5]
  simp only [Bool.false_or]
  rfl

/-- **4. In any context of the world of marks, K1's ruled score of any four distinct distinctions at one cost
is that cost for a distinction with itself and nought for two.** -/
theorem in_the_world_of_marks_K1s_score_of_four_distinct_distinctions_at_one_cost_is_that_cost_on_the_diagonal_and_nought_off_it
    (g : Ctx) (eps : ℝ) (dist : Fin 4 → Dist g) (hinj : Function.Injective dist) (i j : Fin 4) :
    APFPaper5.K1.sourcePartyScore (fun _ : Fin (g.dims.1 + 1) => eps) (maint g) (suff g) (uses g) dist i j =
      if i = j then eps else 0 :=
  the_score_of_a_family_of_distinct_distinctions g _ dist hinj i j

/-- **5. So it meets the hinge's four conditions at that cost, with none supposed.** -/
theorem so_it_meets_the_four_conditions_of_the_hinge_at_that_cost_with_none_supposed
    (g : Ctx) (eps : ℝ) (dist : Fin 4 → Dist g) (hinj : Function.Injective dist) :
    Symm4 (APFPaper5.K1.sourcePartyScore (fun _ : Fin (g.dims.1 + 1) => eps) (maint g) (suff g) (uses g) dist) ∧
      KeptByTheQuarterTurn4
        (APFPaper5.K1.sourcePartyScore (fun _ : Fin (g.dims.1 + 1) => eps) (maint g) (suff g) (uses g) dist) ∧
      ApartAsK1_4
        (APFPaper5.K1.sourcePartyScore (fun _ : Fin (g.dims.1 + 1) => eps) (maint g) (suff g) (uses g) dist) ∧
      UnitsAsK1_4
        (APFPaper5.K1.sourcePartyScore (fun _ : Fin (g.dims.1 + 1) => eps) (maint g) (suff g) (uses g) dist)
        eps :=
  a_table_that_is_one_amount_on_the_diagonal_and_nought_off_it_meets_the_four_conditions_of_the_hinge _ eps
    (in_the_world_of_marks_K1s_score_of_four_distinct_distinctions_at_one_cost_is_that_cost_on_the_diagonal_and_nought_off_it
      g eps dist hinj)

/-- **6. So a count read through it on two ways' numbers is that cost times their overlap.** -/
theorem so_a_count_read_through_it_on_two_ways_numbers_is_that_cost_times_their_overlap
    (g : Ctx) (eps : ℝ) (dist : Fin 4 → Dist g) (hinj : Function.Injective dist) (u v : UWay) :
    form4 (APFPaper5.K1.sourcePartyScore (fun _ : Fin (g.dims.1 + 1) => eps) (maint g) (suff g) (uses g) dist)
        (numU u) (numU v) = eps * (overlapU u v : ℝ) := by
  obtain ⟨hS, hJ, hA, hU⟩ :=
    so_it_meets_the_four_conditions_of_the_hinge_at_that_cost_with_none_supposed g eps dist hinj
  rw [a_score_that_extends_k1_over_a_ways_number_is_forced _ eps hS hJ hA hU]
  have h : (((numU u).r * (numU v).r + (numU u).x * (numU v).x + (numU u).y * (numU v).y +
      (numU u).z * (numU v).z : ℤ) : ℝ) = (overlapU u v : ℝ) := by
    congr 1
    revert u v
    decide
  rw [← h]
  push_cast
  ring

/-- **7. The four outputs' distinctions are distinct; so each is party to its own record and to no other, and
the count read through K1's score of them is the one cost times the overlap.** -/
theorem the_four_outputs_are_distinct_each_is_party_to_its_own_record_and_no_other_and_the_count_is_the_one_cost_times_the_overlap
    (eps : ℝ) :
    Function.Injective outputDist ∧
      (∀ (k : Fin 4) (a : Fin 6),
        APFPaper5.K1.PartyTo (APFPaper5.K1.sourceKeeps (maint twoModulatorsWithOutputsListed)
          (suff twoModulatorsWithOutputsListed) (uses twoModulatorsWithOutputsListed) outputDist) k a ↔
          a = placeOf twoModulatorsWithOutputsListed (outputDist k)) ∧
      (∀ i j : Fin 4,
        APFPaper5.K1.sourcePartyScore (fun _ : Fin 6 => eps) (maint twoModulatorsWithOutputsListed)
          (suff twoModulatorsWithOutputsListed) (uses twoModulatorsWithOutputsListed) outputDist i j =
          if i = j then eps else 0) ∧
      ∀ u v : UWay,
        form4 (APFPaper5.K1.sourcePartyScore (fun _ : Fin 6 => eps) (maint twoModulatorsWithOutputsListed)
          (suff twoModulatorsWithOutputsListed) (uses twoModulatorsWithOutputsListed) outputDist)
          (numU u) (numU v) = eps * (overlapU u v : ℝ) := by
  have hinj : Function.Injective outputDist := by
    intro a b h
    have h1 := the_distinctions_of_the_places_are_distinct twoModulatorsWithOutputsListed h
    have h2 : a.val + 2 = b.val + 2 := congrArg Fin.val h1
    exact Fin.ext (by omega)
  exact ⟨hinj,
    fun k a => a_member_is_party_to_its_own_record_and_to_no_other twoModulatorsWithOutputsListed outputDist k a,
    fun i j =>
      in_the_world_of_marks_K1s_score_of_four_distinct_distinctions_at_one_cost_is_that_cost_on_the_diagonal_and_nought_off_it
        twoModulatorsWithOutputsListed eps outputDist hinj i j,
    fun u v =>
      so_a_count_read_through_it_on_two_ways_numbers_is_that_cost_times_their_overlap
        twoModulatorsWithOutputsListed eps outputDist hinj u v⟩

/-- **8. A wire that redraws every listed cell as it is leaves every own cell as it was.** -/
theorem a_wire_that_redraws_every_listed_cell_as_it_is_leaves_every_own_cell_as_it_was (dims : Nat × Nat)
    (w : Wire dims) (hw : ∀ k : Fin (dims.1 + 1), w.1 k = Expr.var k.val) (z : APFMark.Listed.St dims) :
    (runWire dims w z).1 = z.1 := by
  funext k
  simp [runWire, hw k, drawCell, k.isLt]

/-- **9. The world's clause, by its definition: a set of records is sufficient for a distinction exactly when
the record of its own place is in it.** -/
theorem the_worlds_clause_a_set_of_records_is_sufficient_for_a_distinction_exactly_when_the_record_of_its_own_place_is_in_it
    (g : Ctx) (p : Pr g) (s : Set (Fin (g.dims.1 + 1))) (d : Dist g) :
    suff g p s d ↔ placeOf g d ∈ s := Iff.rfl

/-- **10. The first ring's step, as a wire of this context, is the builder's step underneath and leaves every
own cell as it was.** -/
theorem the_first_rings_step_as_a_wire_of_this_context_is_the_builders_step_underneath_and_leaves_every_own_cell
    (z : St twoModulatorsWithOutputsListed) :
    underneath (runWire (5, 17) firstRingStepListed z) =
        runWire twoModulators.dims (firstRingWire firstCellIn) (underneath z) ∧
      (runWire (5, 17) firstRingStepListed z).1 = z.1 := by
  refine ⟨Prod.ext ?_ ?_, ?_⟩
  · funext k
    fin_cases k <;> rfl
  · funext j
    fin_cases j <;> rfl
  · exact a_wire_that_redraws_every_listed_cell_as_it_is_leaves_every_own_cell_as_it_was (5, 17)
      firstRingStepListed (fun _ => rfl) z

/-- **11. Yet it can change the side of the first output's place; so in the world of marks in word form, where
a wire keeps the record of each place whose side it can change, it keeps that output's record.** -/
theorem yet_it_can_change_the_side_of_the_first_outputs_place_so_in_the_world_in_word_form_it_keeps_that_outputs_record :
    (2 : Fin 6) ∈ canChangeSide twoModulatorsWithOutputsListed (runWire (5, 17) firstRingStepListed) ∧
      (2 : Fin 6) ∈ APFMark.Words.keptFrag twoModulatorsWithOutputsListed twoModulatorsWithOutputsListed
        twoModulatorsWithOutputsListed
        (APFMark.Words.Fr.wire twoModulatorsWithOutputsListed firstRingStepListed) := by
  have hb : (2 : Fin 6) ∈
      canChangeSide twoModulatorsWithOutputsListed (runWire (5, 17) firstRingStepListed) := by
    refine ⟨((fun _ => Form.blank, fun _ => Form.blank) : APFMark.Listed.St (5, 17)), ?_⟩
    decide
  refine ⟨hb, ?_⟩
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, by decide, hb⟩

/-- **12. Where an output's own cell is marked, its place's side reads marked whatever is redrawn off the
list.** -/
theorem where_an_outputs_own_cell_is_marked_its_side_reads_marked_whatever_is_redrawn_off_the_list
    (z : St twoModulatorsWithOutputsListed)
    (f : St twoModulatorsWithOutputsListed → St twoModulatorsWithOutputsListed) (hf : (f z).1 = z.1)
    (h : value (z.1 (2 : Fin 6)) = true) :
    sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (2 : Fin 6) (f z) = true ∧
      sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (2 : Fin 6) z = true := by
  constructor
  · simp [sideAt, hf, h]
  · simp [sideAt, h]

end APFSib.TheOutputsOnTheList
