/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-15, pass 765; research, record 196)
name: APFOne_after_an_opening_that_finds_the_two_ways_on_opposite_sides_rounds_of_both_ways_read_by_makings_reach_a_grid_for_each_way_its_premises_proved
title: After an opening that finds the two ways on opposite sides, rounds of both ways read by makings reach a grid
 for each way, its premises proved
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-15 21:07 Pacific: "pfoeed" (read as "proceed"), on this seat's next step:
 the place object for the grid's end for both ways (MSG 452). Pass 752's end, for the first way alone, extended.
status: PROVED; research rows under record 196.
statement: (1) A round of either way, the opening, and every run of rounds after it bring the context back. (2) A
 round of either way runs along the second axis, the third, then the first. (3) The opening leaves both places where
 they began and finds the two ways on opposite sides. (4) So every run of rounds of both ways after it is open. (5) A
 round letter moves its own way's place by its round and leaves the other's. (6) A making of the second way runs,
 on some side, exactly at the second place of a joint that is not nothing. (7) So after the opening and a run, a
 making of either way runs exactly at that way's place. (8) A round letter acts on the pair of profiles a run leaves.
 (9) Each way's place is the start moved by its own three counts. (10) Two runs leave one pair of profiles exactly
 when their six counts agree. (11) So the pairs of profiles reached are the grid of six axes, a grid of three for
 each way: row 877's premises are met, B01 by the choice of place object, the sentence at runs and record 108's
 condition as theorems.
note: What it means. Pass 764 showed that the runs from the occupant that execute are exactly those whose first
 findings are opposite. The opening settles them once (the first way found on the first side, the second on the
 other) and brings both ways back, so every run after it executes, and the end needs no domain. Each way then has its
 own grid, and the pair is the configuration space of two ways. The other opening (sides exchanged) gives the same
 grid by the same proof, not typed here. WHAT IT DOES NOT SHOW. That the counted end is to be read at whole rounds, or
 after an opening; those are for the Auditor and the author. That the places' labels are derived (as in pass 752).
 That call 7 leaves the count: other ends of record use B01. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Definitions.Def_APFOne_RoundsOfBothWaysAfterAnOpeningThatFindsThemOnOppositeSidesThePairOfPlacesThePairOfMakingProfilesARoundLetterOnItAndTheCounts
import Theorems.Thm_APFOne_the_rooms_records_do_not_tell_where_a_way_is_a_run_round_a_cube_draws_its_first_record_again_and_a_making_reads_the_place_exactly_along_every_open_run
import Theorems.Thm_APFOne_the_grid_read_by_makings_at_whole_rounds_every_run_of_the_first_way_alone_is_open_a_round_takes_the_axes_in_turn_and_the_places_reached_are_the_grid_its_premises_proved
import Theorems.Thm_APFOne_from_the_occupant_a_run_of_both_ways_is_open_exactly_when_the_two_ways_first_hops_fall_on_opposite_sides_and_after_that_each_way_runs_freely
set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper6 APFSib.MobiusOccupant.JointRuns APFOne.TiedHops
namespace APFOne.BothRounds

/-- 1. A round of either way brings the context back. -/
theorem roundHops_ctx (b : Bool) (h : Fin 3 × Bool) (c : TiedGrid.Ctx) :
    (APFOne.Findings.roundHops b h).foldl (fun c h => nextCtx h.1 c) c = c := by
  obtain ⟨c1, c2⟩ := c
  cases b <;> simp only [APFOne.Findings.roundHops, List.foldl_cons, List.foldl_nil, nextCtx] <;>
    (congr 1; omega)

/-- 1. So does the opening. -/
theorem opening_ctx : opening.foldl (fun c h => nextCtx h.1 c) ((0, 0) : TiedGrid.Ctx) = (0, 0) := by
  decide

/-- 1. So does every run of rounds after the opening. -/
theorem run_ctx (w : List (Fin 6 × Bool)) :
    (opening ++ bothRun w).foldl (fun c h => nextCtx h.1 c) ((0, 0) : TiedGrid.Ctx) = (0, 0) := by
  induction w with
  | nil => simpa [bothRun] using opening_ctx
  | cons a w ih =>
    rw [bothRun, ← List.append_assoc, List.foldl_append, ih, roundHops_ctx]

/-- 2. **A round of either way, from the occupant's context, runs along the second axis, the third, then the
first.** -/
theorem roundHops_axes (b : Bool) (h : Fin 3 × Bool) :
    jointRunOf (0, 0) (APFOne.Findings.roundHops b h) =
      [(b, 1, (APFOne.Rounds.roundSign h).1), (b, 2, (APFOne.Rounds.roundSign h).2.1),
        (b, 0, (APFOne.Rounds.roundSign h).2.2)] := by
  have e1 : ((0 : Fin 3) + 1) = 1 := by decide
  have e2 : ((0 : Fin 3) + 1 + 1) = 2 := by decide
  have e3 : ((0 : Fin 3) + 1 + 1 + 1) = 0 := by decide
  cases b <;> simp only [APFOne.Findings.roundHops, jointRunOf, axisAfter, nextCtx] <;> rw [e3, e2, e1]

/-- 3. **The opening leaves both ways' places where they began.** -/
theorem opening_reach (o : V3 × V3) : jointReach (jointRunOf (0, 0) opening) o = o := by
  obtain ⟨⟨x1, y1, z1⟩, ⟨x2, y2, z2⟩⟩ := o
  simp [opening, APFOne.Findings.roundHops, APFOne.Rounds.roundSign, jointRunOf, axisAfter, nextCtx, jointReach,
    MarkGrid.ahead, MarkGrid.behind]



/-- 5. **A round letter moves its own way's place by its round, and leaves the other way's.** -/
theorem placesB_cons (p0 : V3) (h : Fin 6 × Bool) (w : List (Fin 6 × Bool)) :
    placesB p0 (h :: w) =
      if wayOf h.1 = true then (APFOne.Rounds.roundStep (letterOf h) (placesB p0 w).1, (placesB p0 w).2)
      else ((placesB p0 w).1, APFOne.Rounds.roundStep (letterOf h) (placesB p0 w).2) := by
  simp only [placesB, bothRun, ← List.append_assoc, APFOne.Rounds.jointRunOf_append, run_ctx,
    APFOne.Rounds.jointReach_append, roundHops_axes]
  generalize jointReach (jointRunOf (0, 0) (opening ++ bothRun w)) (p0, p0) = c
  cases wayOf h.1 <;> rfl

theorem firstSideOf_append (b x : Bool) : ∀ (l l' : List (Bool × Bool)),
    APFOne.Findings.firstSideOf b l = some x → APFOne.Findings.firstSideOf b (l ++ l') = some x := by
  intro l l'
  induction l with
  | nil => intro h; cases h
  | cons h l ih =>
    obtain ⟨c, y⟩ := h
    rw [List.cons_append, APFOne.Findings.firstSideOf_cons, APFOne.Findings.firstSideOf_cons]
    split_ifs
    · exact id
    · exact ih

/-- 3. **The opening finds the first way on the first side and the second way on the other.** -/
theorem opening_first_sides :
    APFOne.Findings.firstSideOf true opening = some true ∧ APFOne.Findings.firstSideOf false opening = some false := by
  decide

/-- 4. **So every run of rounds of both ways after the opening has every side open** (pass 764, statement 7). -/
theorem run_open (w : List (Fin 6 × Bool)) : AllOpenJ TwoWays.singlet (opening ++ bothRun w) := by
  rw [APFOne.Findings.from_the_occupant_a_run_of_both_ways_is_open_exactly_when_the_two_ways_first_hops_fall_on_opposite_sides]
  intro s t hs ht
  rw [firstSideOf_append _ _ _ _ opening_first_sides.1] at hs
  rw [firstSideOf_append _ _ _ _ opening_first_sides.2] at ht
  cases hs; cases ht; decide

/-- 6. **From a joint at one pair of places that is not nothing, a making of the second way runs at a place, on some
side, exactly at the second place of the pair.** -/
theorem second_making (p q q' : V3) (J : TwoWays.Joint2) (hJ : J ≠ TwoWaysGrid.zeroJ) :
    (∃ t, TwoWaysGrid.openAt false q' t (TwoWaysGrid.onlyAtJ p q J)) ↔ q' = q := by
  constructor
  · rintro ⟨t, p', hp'⟩
    by_contra hne
    have hz : TwoWaysGrid.onlyAtJ p q J p' q' = TwoWaysGrid.zeroJ := by
      simp only [TwoWaysGrid.onlyAtJ]
      rw [if_neg (fun h => hne h.2)]
    rw [hz] at hp'
    cases t <;> simp [TwoWays.secondOpen, MarkWorld.SideOpen, TwoWaysGrid.zeroJ] at hp'
  · intro e
    rw [e]
    have key : ∀ t, TwoWays.secondOpen t J → TwoWaysGrid.openAt false q t (TwoWaysGrid.onlyAtJ p q J) := by
      intro t ht
      refine ⟨p, ?_⟩
      show TwoWays.secondOpen t (if p = p ∧ q = q then J else TwoWaysGrid.zeroJ)
      rw [if_pos ⟨rfl, rfl⟩]
      exact ht
    by_cases h1 : TwoWays.secondOpen true J
    · exact ⟨true, key true h1⟩
    · refine ⟨false, key false ?_⟩
      obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩⟩ := J
      simp only [TwoWays.secondOpen, MarkWorld.SideOpen, not_or, not_not, ne_eq] at h1 ⊢
      by_contra h2
      simp only [not_or, not_not] at h2
      apply hJ
      obtain ⟨⟨r1, r2⟩, r3, r4⟩ := h1
      obtain ⟨⟨r5, r6⟩, r7, r8⟩ := h2
      subst r1 r2 r3 r4 r5 r6 r7 r8
      rfl

/-- 7. **After the opening and a run, a making of either way runs, on some side, exactly at that way's place.** -/
theorem profileB_eq_true (p0 : V3) (w : List (Fin 6 × Bool)) (b : Bool) (q : V3) :
    profileB p0 w b q = true ↔ q = (if b = true then (placesB p0 w).1 else (placesB p0 w).2) := by
  obtain ⟨y, hy, hyf⟩ := APFOne.TiedHops.a_run_of_hops_of_both_ways_with_every_side_open_leaves_one_joint_where_the_run_reaches
    (opening ++ bothRun w) (0, 0) (p0, p0) TwoWays.singlet (TiedGrid.occ p0) rfl (run_open w)
  have hJ := APFOne.Redraw.what_an_open_run_carries_is_not_nothing _ (0, 0) _
    APFOne.Redraw.the_singlet_is_not_nothing (run_open w)
  unfold profileB
  rw [@decide_eq_true_iff _ (Classical.dec _)]
  have hf : ∀ q', (∃ s, TwoWaysGrid.openAt b q' s y.2) ↔
      q' = (if b = true then (placesB p0 w).1 else (placesB p0 w).2) := by
    intro q'
    rw [hyf]
    cases b
    · exact second_making _ _ q' _ hJ
    · exact APFOne.Redraw.a_making_of_the_first_way_runs_somewhere_exactly_where_the_joint_is _ _ q' _ hJ
  constructor
  · rintro ⟨y', hy', hq⟩
    rw [APFOne.Rounds.executes_tied_unique _ _ _ _ hy' hy] at hq
    exact (hf q).mp hq
  · intro hq
    exact ⟨y, hy, (hf q).mpr hq⟩



/-- 8. **The motion descends:** a round letter acts on the pair of profiles a run leaves. -/
theorem profileB_cons (p0 : V3) (h : Fin 6 × Bool) (w : List (Fin 6 × Bool)) :
    profileB p0 (h :: w) = hopB h (profileB p0 w) := by
  funext b q
  simp only [hopB]
  split_ifs with hb
  · rw [Bool.eq_iff_iff, profileB_eq_true, profileB_eq_true, placesB_cons]
    subst hb
    cases hw : wayOf h.1 <;> simp only [if_true, Bool.false_eq_true, if_false] <;>
      (constructor
       · rintro rfl; exact APFOne.Rounds.roundBack_roundStep _ _
       · intro e; rw [← e, APFOne.Rounds.roundStep_roundBack])
  · rw [Bool.eq_iff_iff, profileB_eq_true, profileB_eq_true, placesB_cons]
    cases b <;> cases hw : wayOf h.1 <;> simp_all

theorem countB_nil : countB [] = 0 := by
  funext i; simp [countB, APFOriented.omult, APFOriented.runDrawing]

/-- 9. A run's counts, letter by letter. -/
theorem countB_cons (h : Fin 6 × Bool) (w : List (Fin 6 × Bool)) :
    countB (h :: w) = (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + countB w := by
  funext i
  obtain ⟨j, b⟩ := h
  simp only [countB, APFOriented.omult, APFOriented.runDrawing, APFOriented.hopBack, List.count_cons,
    Pi.add_apply]
  fin_cases i <;> fin_cases j <;> cases b <;> simp <;> omega

/-- 9. **Each way's place is the start moved by its own three counts**, along `(1, 1, 1)`, `(1, 1, -1)` and
`(1, -1, 1)`. -/
theorem placesB_coords (p0 : V3) (w : List (Fin 6 × Bool)) :
    placesB p0 w =
      (⟨p0.x + (countB w 0 + countB w 1 + countB w 2), p0.y + (countB w 0 + countB w 1 - countB w 2),
          p0.z + (countB w 0 - countB w 1 + countB w 2)⟩,
        ⟨p0.x + (countB w 3 + countB w 4 + countB w 5), p0.y + (countB w 3 + countB w 4 - countB w 5),
          p0.z + (countB w 3 - countB w 4 + countB w 5)⟩) := by
  induction w with
  | nil =>
    have h0 : placesB p0 [] = (p0, p0) := by
      simp only [placesB, bothRun, List.append_nil]; exact opening_reach _
    rw [h0, countB_nil]
    simp only [Pi.zero_apply, add_zero, sub_zero]
  | cons h w ih =>
    rw [placesB_cons, ih, countB_cons]
    obtain ⟨j, b⟩ := h
    fin_cases j <;> cases b <;>
      simp [wayOf, letterOf, APFOne.Rounds.roundStep, APFOne.Rounds.roundSign, APFSib.ExitTwo.hopPlace,
        MarkGrid.ahead, MarkGrid.behind] <;> omega



/-- 10. **Unit action and no wrap:** two runs leave one pair of profiles exactly when their six counts agree. -/
theorem two_runs_leave_one_pair_of_profiles_exactly_when_their_six_counts_agree (p0 : V3) (w w' : List (Fin 6 × Bool)) :
    profileB p0 w = profileB p0 w' ↔ countB w = countB w' := by
  constructor
  · intro H
    have h1 : profileB p0 w' true (placesB p0 w).1 = true := by
      rw [← H, profileB_eq_true]; rfl
    have h2 : profileB p0 w' false (placesB p0 w).2 = true := by
      rw [← H, profileB_eq_true]; rfl
    rw [profileB_eq_true] at h1 h2
    simp only [if_true, Bool.false_eq_true, if_false] at h1 h2
    rw [placesB_coords, placesB_coords] at h1 h2
    simp only [V3.mk.injEq] at h1 h2
    obtain ⟨hx, hy, hz⟩ := h1
    obtain ⟨hx', hy', hz'⟩ := h2
    funext i
    fin_cases i <;> simp <;> omega
  · intro hc
    funext b q
    rw [Bool.eq_iff_iff, profileB_eq_true, profileB_eq_true, placesB_coords, placesB_coords, hc]

/-- 11. **The grid's end for both ways, read by makings at whole rounds.** Row 877's end with its three premises
met, on six round letters: the places are told apart by what they let run, and the sentence at runs and record
108's condition are theorems. Each way's place is a grid of three axes, the two independent. -/
theorem the_pairs_of_places_reached_by_rounds_of_both_ways_read_by_makings_are_a_grid_for_each_way (p0 : V3) :
    ∃ e : {S : Bool → V3 → Bool // ∃ w, profileB p0 w = S} ≃ (Fin 6 → ℤ),
      e ⟨profileB p0 [], [], rfl⟩ = 0 ∧
      (∀ (i : Fin 6) (p q : {S : Bool → V3 → Bool // ∃ w, profileB p0 w = S}),
        q.1 = hopB (i, true) p.1 → e q = e p + Pi.single i 1) ∧
      ∀ (i : Fin 6) (p q : {S : Bool → V3 → Bool // ∃ w, profileB p0 w = S}),
        q.1 = hopB (i, false) p.1 → e q = e p - Pi.single i 1 := by
  refine APFSib.GridWithoutRulingA.the_places_the_runs_reach_are_the_grid_without_ruling_A
    hopB (profileB p0 []) (profileB p0) countB rfl (profileB_cons p0) countB_nil countB_cons
    (fun (k : Bool × V3) S => S k.1 k.2) (fun S T h => funext fun b => funext fun q => h (b, q)) ?_ ?_
  · intro k w w' H
    have hc : countB w = countB w' := funext fun i => congrFun H (i, true)
    rw [(two_runs_leave_one_pair_of_profiles_exactly_when_their_six_counts_agree p0 w w').mpr hc]
  · intro w H
    rw [two_runs_leave_one_pair_of_profiles_exactly_when_their_six_counts_agree, countB_nil] at H
    exact H

end APFOne.BothRounds
