/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-14, pass 736; research, record 196)
name: APFOne_B29c_from_the_occupant_at_gTwo_the_families_are_the_runs_from_its_tied_joint_and_its_protocol_with_a_runs_word_appended_still_keeps_the_three_it_carries
title: B29c. From the occupant at gTwo, the families are the runs from its own tied joint; and its protocol, with a
 run's word appended, still keeps the three distinctions it carries
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-14 13:08 Pacific: "yes", to go on to B29c (TARGET by the builder, B29,
 12:01: step 3, (b) the families read from occTwo p0 and (c) the full task with pKeepTwo p0). Used: B29a and B29b
 (rows 1595 to 1597); packet 29 (row 1547: a run carries a joint at one pair of places to the pair it reaches, each
 way moved by its own hops); the occupant where the coupled step lives and its theorems (pKeepTwo draws exactly
 heldTwo; the one world's paired words keep what their parts keep).
status: PROVED for the one world as supplied; research row under record 196. No claim beyond the statement.
statement: (1) The tied grid's occupant is what the pair's making of the side opposed at p0 leaves, from blank
 records and any field whose joint at p0, p0 gains the tied joint on that side; the tied joint is such a field, so
 the occupant is a fixed state of that making. (2) From the occupant at gTwo, after the grid's own ticks, the joint
 field is the sum over the runs along them; each run's term is one joint at the pair of places its own hops reach
 from p0, carrying what the run makes of the tied joint; and each term is nothing or what the run's word, carried
 beside the marks, leaves from the occupant's own state. (3) The occupant's protocol executes from its state and
 leaves the grid's half as it was. (4) The occupant's protocol with a run's carried word appended keeps what each
 keeps. (5) So for every run with every side open, the appended word executes from the occupant's state; and for
 each of the three distinctions the occupant carries, a record it keeps reads that distinction. (6) A run's word with
 at least one hop is not one of the tied grid's protocols at its start context: its first making's record is no
 reading's record there.
note: This is B29c. The bill (B29d) is not touched. The families here are the run families of the field, as in
 packets 28 to 30; reading them as held families goes through the dictionary (record 197), which stays a choice
 (A18). (6) says the appended word is a continuation of the occupant's protocol, not itself a protocol, so the full
 task is said of what it keeps. The coupled step and moving the world as a native fragment are not touched. No lane.
 No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim
 that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_B29b_in_the_one_world_a_hop_of_either_way_beside_the_marks_runs_as_on_the_tied_grid_and_leaves_the_marks_and_from_the_occupant_at_gTwo_every_first_hop_runs
import Theorems.Thm_APFOne_the_one_world_meets_the_proposed_form_of_the_reduced_B06_with_its_occupant_where_the_coupled_step_lives_and_the_coupled_step_can_follow_the_occupants_state
import Theorems.Thm_APFOne_the_one_worlds_protocols_one_record_each_every_record_drawn_and_a_protocol_that_draws_nothing

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper6
open APFSib.MobiusOccupant.JointRuns

namespace APFOne.TiedHops

/-- 1. The tied joint gains itself on the side opposed. -/
theorem the_tied_joint_gains_itself_on_the_side_opposed :
    TwoWaysGrid.gainPair false TwoWays.singlet = TwoWays.singlet := rfl

/-- 1. The tied grid's occupant is what the pair's making of the side opposed at `p0` leaves, from blank records and
any field whose joint at `p0, p0` gains the tied joint on that side. -/
theorem the_occupant_is_what_the_pairs_making_of_the_side_opposed_leaves (p0 : V3) (Ψ : TwoWaysGrid.JField)
    (hΨ : TwoWaysGrid.gainPair false (Ψ p0 p0) = TwoWays.singlet) :
    TiedGrid.runs (TiedGrid.Fr.mkPair (0, 0) p0 false) ((fun _ => false, Ψ) : TiedGrid.St) ∧
      TiedGrid.act (TiedGrid.Fr.mkPair (0, 0) p0 false) ((fun _ => false, Ψ) : TiedGrid.St) = TiedGrid.occ p0 := by
  refine ⟨?_, ?_⟩
  · show TwoWaysGrid.gainPair false (Ψ p0 p0) ≠ TwoWaysGrid.zeroJ
    rw [hΨ]
    intro h
    have h1 := congrArg (fun K : TwoWays.Joint2 => K.1.y) h
    simp [TwoWays.singlet, TwoWaysGrid.zeroJ] at h1
  · show (Function.update (fun _ => false) (TiedGrid.pairRec (0, 0) p0 false) true,
      TwoWaysGrid.onlyAtJ p0 p0 (TwoWaysGrid.gainPair false (Ψ p0 p0))) = TiedGrid.occ p0
    rw [hΨ]
    refine Prod.ext ?_ rfl
    funext r
    by_cases hr : r = TiedGrid.pairRec (0, 0) p0 false
    · subst hr
      simp [TiedGrid.occ]
    · simp [TiedGrid.occ, hr]

/-- 1. The tied joint is such a field, so the occupant is a fixed state of that making. -/
theorem the_occupant_is_a_fixed_state_of_the_pairs_making_of_the_side_opposed (p0 : V3) :
    TiedGrid.runs (TiedGrid.Fr.mkPair (0, 0) p0 false) ((fun _ => false, (TiedGrid.occ p0).2) : TiedGrid.St) ∧
      TiedGrid.act (TiedGrid.Fr.mkPair (0, 0) p0 false) ((fun _ => false, (TiedGrid.occ p0).2) : TiedGrid.St) =
        TiedGrid.occ p0 := by
  refine the_occupant_is_what_the_pairs_making_of_the_side_opposed_leaves p0 _ ?_
  show TwoWaysGrid.gainPair false (TwoWaysGrid.onlyAtJ p0 p0 TwoWays.singlet p0 p0) = TwoWays.singlet
  simp only [TwoWaysGrid.onlyAtJ, and_self, if_true]
  rfl

/-- 2. A run's term from the occupant's joint is one joint at the pair of places its own hops reach from `p0`,
carrying what the run makes of the tied joint. -/
theorem a_runs_term_from_the_occupants_joint (p0 : V3) (r : List (Bool × Fin 3 × Bool)) :
    jointRunField r (APFOne.occTwo p0).1.2 =
      TwoWaysGrid.onlyAtJ (APFSib.MobiusOccupant.SumOverRuns.reach (hopsOf true r) p0)
        (APFSib.MobiusOccupant.SumOverRuns.reach (hopsOf false r) p0) (jointCarried r TwoWays.singlet) := by
  show jointRunField r (TwoWaysGrid.onlyAtJ p0 p0 TwoWays.singlet) = _
  rw [a_joint_run_carries_a_joint_at_one_pair_of_places_to_the_pair_it_reaches,
    each_ways_place_is_moved_by_its_own_hops]

/-- 2. From the occupant at `gTwo`, after the grid's own ticks, the joint field is the sum over the runs along them;
each run's term is one joint at the pair of places its own hops reach from `p0`; and each term is nothing or what
the run's word, carried beside the marks, leaves from the occupant's own state. -/
theorem from_the_occupant_the_field_after_the_grids_ticks_is_the_sum_over_its_runs_each_read_off_its_own_word
    (p0 : V3) (ws : List Bool) :
    jointTicks (jointAxesFrom APFOne.gTwo.1 ws) (APFOne.occTwo p0).1.2 =
        ((jointRunsAlong (jointAxesFrom APFOne.gTwo.1 ws)).map (fun r =>
          TwoWaysGrid.onlyAtJ (APFSib.MobiusOccupant.SumOverRuns.reach (hopsOf true r) p0)
            (APFSib.MobiusOccupant.SumOverRuns.reach (hopsOf false r) p0) (jointCarried r TwoWays.singlet))).sum ∧
      ∀ r ∈ jointRunsAlong (jointAxesFrom APFOne.gTwo.1 ws), ∃ h : List (Bool × Bool), h.map Prod.fst = ws ∧
        r = jointRunOf APFOne.gTwo.1 h ∧
        (jointRunField r (APFOne.occTwo p0).1.2 = noJField ∨
          ∃ Z : APFOne.St ((jointRunWord APFOne.gTwo.1 (p0, p0) h).1, APFOne.gTwo.2),
            Executes APFOne.step (APFOne.liftGrid APFOne.gTwo.2 (jointRunWord APFOne.gTwo.1 (p0, p0) h).2)
              (APFOne.occTwo p0) Z ∧ Z.2 = (APFOne.occTwo p0).2 ∧ Z.1.2 = jointRunField r (APFOne.occTwo p0).1.2) := by
  obtain ⟨hsum, hruns⟩ := in_the_one_world_each_runs_term_is_nothing_or_what_its_carried_word_leaves
    APFOne.gTwo.2 APFOne.gTwo.1 ws (p0, p0) TwoWays.singlet (APFOne.occTwo p0)
    (the_occupants_joint_is_the_tied_one_at_one_pair_of_places p0)
  refine ⟨?_, hruns⟩
  rw [show (APFOne.occTwo p0).1.2 = TwoWaysGrid.onlyAtJ (p0, p0).1 (p0, p0).2 TwoWays.singlet from rfl, hsum]
  congr 1
  apply List.map_congr_left
  intro r _
  exact a_runs_term_from_the_occupants_joint p0 r

/-- 3. The occupant's protocol executes from its state and leaves the grid's half as it was. -/
theorem the_occupants_protocol_executes_from_its_state_and_leaves_the_grids_half (p0 : V3) :
    ∃ Y : APFOne.St APFOne.gTwo, Executes APFOne.step (APFOne.pKeepTwo p0).val.2 (APFOne.occTwo p0) Y ∧
      Y.1 = (APFOne.occTwo p0).1 := by
  obtain ⟨zm, hzm⟩ := (APFMark.Words.every_wire_can_follow_every_state APFMark.Inside.twoModulators
    (APFMark.Inside.prWire APFMark.Inside.twoModulators.dims
      (APFMark.Inside.marksAt APFMark.Inside.twoModulators Finset.univ)) (APFOne.occTwo p0).2).1
  refine ⟨((APFOne.occTwo p0).1, zm), (executes_append APFOne.step _ _ _ _).mpr ⟨APFOne.occTwo p0, ?_, ?_⟩, rfl⟩
  · refine (APFOne.a_grid_word_runs_in_the_one_world_exactly_as_alone APFMark.Inside.twoModulators
      (APFPaper6.TiedGrid.pKeep p0).val.2 (APFOne.occTwo p0).2 (APFOne.occTwo p0).1 (APFOne.occTwo p0)).mpr ⟨?_, rfl⟩
    exact ⟨(APFOne.occTwo p0).1, ⟨decide_eq_true rfl, rfl⟩, rfl⟩
  · exact (APFOne.a_marks_word_runs_in_the_one_world_exactly_as_alone _ _ (APFOne.occTwo p0).1 (APFOne.occTwo p0).2
      ((APFOne.occTwo p0).1, zm)).mpr ⟨hzm, rfl⟩

/-- 4. The occupant's protocol with a run's carried word appended keeps what each keeps. -/
theorem the_occupants_protocol_with_a_runs_word_appended_keeps_what_each_keeps (p0 : V3) (h : List (Bool × Bool)) :
    keptByFragments (Rec := APFOne.Rec) APFOne.keptFrag APFOne.gTwo
        ((APFOne.pKeepTwo p0).val.2.append
          (APFOne.liftGrid APFOne.gTwo.2 (jointRunWord APFOne.gTwo.1 (p0, p0) h).2)) =
      keptByFragments (Rec := APFOne.Rec) APFOne.keptFrag APFOne.gTwo (APFOne.pKeepTwo p0).val.2 ∪
        keptByFragments (Rec := APFOne.Rec) APFOne.keptFrag APFOne.gTwo
          (APFOne.liftGrid APFOne.gTwo.2 (jointRunWord APFOne.gTwo.1 (p0, p0) h).2) :=
  APFOne.what_a_word_then_another_keeps APFOne.gTwo _ _

/-- 5. For every run with every side open, the occupant's protocol with the run's carried word appended executes from
the occupant's state; and for each of the three distinctions the occupant carries, a record it keeps reads that
distinction. -/
theorem the_occupants_protocol_with_a_runs_word_appended_runs_and_still_keeps_the_three (p0 : V3)
    (h : List (Bool × Bool)) (hall : AllOpenJ TwoWays.singlet h) :
    (∃ Z : APFOne.St ((jointRunWord APFOne.gTwo.1 (p0, p0) h).1, APFOne.gTwo.2),
      Executes APFOne.step ((APFOne.pKeepTwo p0).val.2.append
        (APFOne.liftGrid APFOne.gTwo.2 (jointRunWord APFOne.gTwo.1 (p0, p0) h).2)) (APFOne.occTwo p0) Z ∧
        Z.1.2 = jointRunField (jointRunOf APFOne.gTwo.1 h) (APFOne.occTwo p0).1.2) ∧
      ∀ D ∈ APFOne.heldTwo p0, ∃ r ∈ keptByFragments (Rec := APFOne.Rec) APFOne.keptFrag APFOne.gTwo
        ((APFOne.pKeepTwo p0).val.2.append
          (APFOne.liftGrid APFOne.gTwo.2 (jointRunWord APFOne.gTwo.1 (p0, p0) h).2)), APFOne.Reads APFOne.gTwo r D.val := by
  refine ⟨?_, fun D hD => ?_⟩
  · obtain ⟨Y, hY, hY1⟩ := the_occupants_protocol_executes_from_its_state_and_leaves_the_grids_half p0
    have hx : Y.1.2 = TwoWaysGrid.onlyAtJ (p0, p0).1 (p0, p0).2 TwoWays.singlet := by rw [hY1]; rfl
    obtain ⟨Z, hZ, -, hZf⟩ := in_the_one_world_a_run_of_hops_of_both_ways_with_every_side_open_runs_and_leaves_the_marks
      APFOne.gTwo.2 h APFOne.gTwo.1 (p0, p0) TwoWays.singlet Y hx hall
    exact ⟨Z, (executes_append APFOne.step _ _ _ _).mpr ⟨Y, hY, hZ⟩, hZf⟩
  · obtain ⟨σ, hσ, ⟨r, hr, hread⟩, -⟩ := (APFOne.the_occupants_protocol_draws_exactly_the_three p0).1 D hD
    refine ⟨r, ?_, hread⟩
    rw [the_occupants_protocol_with_a_runs_word_appended_keeps_what_each_keeps]
    exact Finset.mem_union_left _ (hσ hr)

theorem a_ways_axis_moves_on_at_its_tick : ∀ a : Fin 3, a + 1 ≠ a := by decide

/-- 6. A run's word with at least one hop is not one of the tied grid's protocols at its start context: its first
making's record is no reading's record there. -/
theorem a_runs_word_with_a_hop_is_not_a_protocol_at_its_start_context (c : TiedGrid.Ctx) (o : V3 × V3)
    (wsd : Bool × Bool) (t : List (Bool × Bool)) :
    jointRunWord c o (wsd :: t) ∉ TiedGrid.protocols c := by
  intro hp
  obtain ⟨w, s⟩ := wsd
  have hmem : TiedGrid.wayRec w (nextCtx w c) (placeOf w (movePair w (axisAfter w c) s o)) s ∈
      keptByFragments (Rec := fun _ => TiedGrid.Rc) TiedGrid.keptFrag c (jointRunWord c o ((w, s) :: t)).2 := by
    show _ ∈ TiedGrid.keptFrag c c (nextCtx w c) (tickOf w c) ∪ (TiedGrid.keptFrag c (nextCtx w c) (nextCtx w c)
      (TiedGrid.Fr.mk (nextCtx w c) w (placeOf w (movePair w (axisAfter w c) s o)) s) ∪ _)
    exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
  obtain ⟨d, hd⟩ := hp _ hmem
  rcases d with ⟨w', p', s'⟩ | ⟨p', u⟩
  · have hd' : (Sum.inl (TwoWaysGrid.recAt w (nextCtx w c) (placeOf w (movePair w (axisAfter w c) s o)) s) :
        TiedGrid.Rc) = Sum.inl (TwoWaysGrid.recAt w' c p' s') := hd
    have e := Sum.inl_injective hd'
    simp only [TwoWaysGrid.recAt, Prod.mk.injEq] at e
    obtain ⟨rfl, -, he, -⟩ := e
    cases w
    · exact a_ways_axis_moves_on_at_its_tick c.2 he
    · exact a_ways_axis_moves_on_at_its_tick c.1 he
  · exact Sum.inl_ne_inr hd

end APFOne.TiedHops
