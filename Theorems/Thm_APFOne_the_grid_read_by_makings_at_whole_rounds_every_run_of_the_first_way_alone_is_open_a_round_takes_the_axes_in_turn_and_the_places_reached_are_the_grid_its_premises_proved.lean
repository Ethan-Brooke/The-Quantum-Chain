/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-15, pass 752; research, record 196)
name: APFOne_the_grid_read_by_makings_at_whole_rounds_every_run_of_the_first_way_alone_is_open_a_round_takes_the_axes_in_turn_and_the_places_reached_are_the_grid_its_premises_proved
title: The grid read by makings at whole rounds: every run of the first way alone is open, a round takes the axes
 in turn, and the places reached are the grid, its premises proved
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-15 07:47 Pacific: "Let's return to the grid". Auditor 178 on MSG 433:
 location in the supplied tied grid, yes; deriving the grid from those probes, no; still needed: an intrinsic place
 observation, well-defined signed moves on its classes, unit action and no wrap, with the selected end using only
 those. Used: row 1623's statement 7 (along every open run a making of the first way runs exactly where the run
 reaches) and row 877's end (the grid's end without ruling A).
status: PROVED for the tied grid as supplied, first way alone; research rows under record 196. No claim beyond the
 statement.
statement: (1) The first way's hops carry the occupant's joint among seventeen joints, none of them nothing. (2) So
 every run of the first way alone from the occupant has every side open. (3) A run's reached state is one. (4) A
 way's hops take the axes in turn, set by the count of its own ticks: from the occupant's context the first way's
 three hops run along the second axis, the third, then the first, and bring the context back (a round). (5) A
 round moves the first way's place by those three hops. (6) After a run of rounds, a making of the first way runs,
 on some side, exactly at the place reached. (7) A round letter acts on the profile a run leaves: the motion
 descends. (8) The place reached is the start moved by the round counts along (1, 1, 1), (1, 1, -1) and (1, -1, 1).
 (9) Two runs of rounds leave one profile exactly when their counts agree. (10) So the profiles reached by runs of
 rounds are the grid of three axes: the start at nought, each round letter forward a unit step and back the unit
 step back; row 877's premises are met, B01 by the choice of place object (the profile), the sentence at runs and
 record 108's condition as theorems. (11) At whole rounds the place moved has three coordinates of one parity, so
 one step along the first axis is reached by no run of rounds.
note: What it means. The place object here is what the world lets run, a profile of makings, and the moves are the
 world's own words: rounds of three hops. With that object the grid's end takes none of its three premises as an
 input. A single hop is not a free move along an axis of choice: a way's axis is set by how many hops it has made,
 so the unit step is a round, and at whole rounds the places reached are the body-centred lattice, whose eight unit
 moves are the body diagonals. Physics, by hand: the eight body diagonals generate the body-centred cubic Cayley
 graph of the integer lattice, the lattice on which the two-component unitary automata of Bialynicki-Birula and of
 D'Ariano and Perinotti, Weyl's in the limit, live; a fit noted, not derived. WHAT IT DOES NOT SHOW. The second way,
 or both ways together (where some runs close). That the places' labels are derived: the makings are labelled by
 the supplied grid's places, and the round acts through the world's own steps ahead and behind. That the counted
 end is to be read at whole rounds and not at single hops; that is for the Auditor and the author. That call 7
 leaves the count: other ends of record use B01. No lane. No claim that the transfer is forced, that the carrier
 gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Definitions.Def_APFOne_TheFirstWaysRoundThreeHopsOnTheThreeAxesInTurnThePlaceItMovesTheMakingProfileOfAStateAndTheSeventeenJointsTheFirstWaysHopsCarry
import Theorems.Thm_APFOne_the_rooms_records_do_not_tell_where_a_way_is_a_run_round_a_cube_draws_its_first_record_again_and_a_making_reads_the_place_exactly_along_every_open_run
import Theorems.Thm_APFSib_the_grids_end_holds_without_ruling_A_the_rule_at_each_place_is_named_by_no_other_premise_and_not_in_the_conclusion_so_its_premise_does_no_work

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper6 APFSib.MobiusOccupant.JointRuns APFOne.TiedHops

namespace APFOne.Rounds

/-- 1. The first way's hops carry each of the seventeen joints to one of them, and never to nothing. -/
theorem seventeen_closed : ∀ J ∈ seventeen, ∀ s : Bool,
    carriedFirst s J ∈ seventeen ∧ carriedFirst s J ≠ TwoWaysGrid.zeroJ := by
  decide

/-- 1. The occupant's joint is one of the seventeen. -/
theorem singlet_mem : TwoWays.singlet ∈ seventeen := by decide

/-- 2. Every run of the first way alone, from a joint among the seventeen, has every side open. -/
theorem every_run_of_the_first_way_alone_is_open (r : List (Bool × Bool)) (hr : ∀ h ∈ r, h.1 = true) :
    ∀ J ∈ seventeen, AllOpenJ J r := by
  induction r with
  | nil => intro J _; trivial
  | cons h r ih =>
    intro J hJ
    obtain ⟨b, s⟩ := h
    have hb : b = true := hr (b, s) (List.mem_cons_self ..)
    subst hb
    have hc := seventeen_closed J hJ s
    refine ⟨hc.2, ?_⟩
    exact ih (fun h' hh' => hr h' (List.mem_cons_of_mem _ hh')) _ hc.1

theorem roundsRun_first (w : List (Fin 3 × Bool)) : ∀ h ∈ roundsRun w, h.1 = true := by
  induction w with
  | nil => intro h hh; simp [roundsRun] at hh
  | cons a w ih =>
    intro h hh
    simp only [roundsRun, List.mem_append] at hh
    rcases hh with hh | hh
    · exact ih h hh
    · simp only [roundSides, List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl <;> rfl

/-- 2. So every run of rounds from the occupant has every side open. -/
theorem rounds_are_open (w : List (Fin 3 × Bool)) : AllOpenJ TwoWays.singlet (roundsRun w) :=
  every_run_of_the_first_way_alone_is_open _ (roundsRun_first w) _ singlet_mem

/-- 3. A run's reached state is one: the tied grid's step is a function where it runs. -/
theorem executes_tied_unique : ∀ {g h : TiedGrid.Ctx} (W : Word TiedGrid.Fr g h) (x y y' : TiedGrid.St),
    Executes TiedGrid.step W x y → Executes TiedGrid.step W x y' → y = y' := by
  intro g h W
  induction W with
  | nil _ => intro x y y' h1 h2; exact h1.symm.trans h2
  | cons f w ih =>
    intro x y y' h1 h2
    obtain ⟨z, hz, hw⟩ := h1
    obtain ⟨z', hz', hw'⟩ := h2
    have : z = z' := hz.2.trans hz'.2.symm
    subst this
    exact ih z y y' hw hw'

theorem jointReach_append (l l' : List (Bool × Fin 3 × Bool)) (o : V3 × V3) :
    jointReach (l ++ l') o = jointReach l' (jointReach l o) := by
  induction l generalizing o with
  | nil => rfl
  | cons h l ih => exact ih _

theorem jointRunOf_append (r r' : List (Bool × Bool)) (c : TiedGrid.Ctx) :
    jointRunOf c (r ++ r') = jointRunOf c r ++ jointRunOf (r.foldl (fun c h => nextCtx h.1 c) c) r' := by
  induction r generalizing c with
  | nil => rfl
  | cons h r ih => simp only [List.cons_append, jointRunOf, List.foldl_cons, ih]

theorem roundsRun_ctx (w : List (Fin 3 × Bool)) :
    (roundsRun w).foldl (fun c h => nextCtx h.1 c) ((0, 0) : TiedGrid.Ctx) = (0, 0) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [roundsRun, List.foldl_append, ih]
    simp only [roundSides, List.foldl_cons, List.foldl_nil, nextCtx]
    decide

/-- 5. A round moves the first way's place by one hop on the second axis, one on the third, one on the first. -/
theorem placeR_cons (p0 : V3) (h : Fin 3 × Bool) (w : List (Fin 3 × Bool)) :
    placeR p0 (h :: w) = roundStep h (placeR p0 w) := by
  simp only [placeR, roundsRun, jointRunOf_append, roundsRun_ctx, jointReach_append]
  generalize jointReach (jointRunOf (0, 0) (roundsRun w)) (p0, p0) = c
  rfl

/-- 6. After a run of rounds from the occupant, a making of the first way runs, on some side, exactly at the place
the run reaches. -/
theorem reachProfile_eq_true (p0 : V3) (w : List (Fin 3 × Bool)) (q : V3) :
    reachProfile p0 w q = true ↔ q = placeR p0 w := by
  obtain ⟨y, hy, hf⟩ := APFOne.Redraw.along_every_open_run_a_making_of_the_first_way_runs_exactly_where_the_run_reaches
    p0 (roundsRun w) (rounds_are_open w)
  unfold reachProfile
  rw [@decide_eq_true_iff _ (Classical.dec _)]
  constructor
  · rintro ⟨y', hy', hq⟩
    rw [executes_tied_unique _ _ _ _ hy' hy] at hq
    exact (hf q).mp hq
  · intro hq
    exact ⟨y, hy, (hf q).mpr hq⟩

theorem hopPlace_back (k : Fin 3) (s : Bool) (q : V3) :
    APFSib.ExitTwo.hopPlace k (!s) (APFSib.ExitTwo.hopPlace k s q) = q := by
  rcases k with ⟨_ | _ | _ | n, hk⟩ <;> cases s <;>
    simp [APFSib.ExitTwo.hopPlace, MarkGrid.ahead, MarkGrid.behind] <;> omega

theorem roundBack_roundStep (h : Fin 3 × Bool) (q : V3) : roundBack h (roundStep h q) = q := by
  simp only [roundBack, roundStep, hopPlace_back]

theorem roundStep_roundBack (h : Fin 3 × Bool) (q : V3) : roundStep h (roundBack h q) = q := by
  have e := fun k s (q : V3) => hopPlace_back k (!s) q
  simp only [Bool.not_not] at e
  simp only [roundBack, roundStep, e]

/-- 7. The motion descends: a round letter acts on the profile a run leaves. -/
theorem reachProfile_cons (p0 : V3) (h : Fin 3 × Bool) (w : List (Fin 3 × Bool)) :
    reachProfile p0 (h :: w) = roundOnProfile h (reachProfile p0 w) := by
  funext q
  rw [Bool.eq_iff_iff, reachProfile_eq_true, roundOnProfile, reachProfile_eq_true, placeR_cons]
  constructor
  · rintro rfl; exact roundBack_roundStep h _
  · intro e; rw [← e, roundStep_roundBack]

theorem roundCount_nil : roundCount [] = 0 := by
  funext i; simp [roundCount, APFOriented.omult, APFOriented.runDrawing]

theorem roundCount_cons (h : Fin 3 × Bool) (w : List (Fin 3 × Bool)) :
    roundCount (h :: w) = (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + roundCount w := by
  funext i
  obtain ⟨j, b⟩ := h
  simp only [roundCount, APFOriented.omult, APFOriented.runDrawing, APFOriented.hopBack, List.count_cons,
    Pi.add_apply]
  fin_cases i <;> fin_cases j <;> cases b <;> simp <;> omega

/-- 8. The place reached is the start moved by the round counts along `(1, 1, 1)`, `(1, 1, -1)` and `(1, -1, 1)`. -/
theorem placeR_coords (p0 : V3) (w : List (Fin 3 × Bool)) :
    placeR p0 w = ⟨p0.x + (roundCount w 0 + roundCount w 1 + roundCount w 2),
      p0.y + (roundCount w 0 + roundCount w 1 - roundCount w 2),
      p0.z + (roundCount w 0 - roundCount w 1 + roundCount w 2)⟩ := by
  induction w with
  | nil =>
    simp only [roundCount_nil, Pi.zero_apply, add_zero, sub_zero]
    rfl
  | cons h w ih =>
    rw [placeR_cons, ih, roundCount_cons]
    obtain ⟨j, b⟩ := h
    fin_cases j <;> cases b <;>
      simp [roundStep, roundSign, APFSib.ExitTwo.hopPlace, MarkGrid.ahead, MarkGrid.behind] <;> omega

/-- 4. The first way's three hops from the occupant's context run along the second axis, the third, then the
first, and bring the context back. -/
theorem a_round_takes_the_axes_in_turn_and_brings_the_context_back (a b c : Bool) :
    jointRunOf (0, 0) [(true, a), (true, b), (true, c)] = [(true, 1, a), (true, 2, b), (true, 0, c)] ∧
      [(true, a), (true, b), (true, c)].foldl (fun c h => nextCtx h.1 c) ((0, 0) : TiedGrid.Ctx) = (0, 0) := by
  refine ⟨?_, ?_⟩
  · simp only [jointRunOf, axisAfter, nextCtx]
    have h1 : ((0 : Fin 3) + 1) = 1 := by decide
    have h2 : ((1 : Fin 3) + 1) = 2 := by decide
    have h3 : ((1 : Fin 3) + 1 + 1) = 0 := by decide
    rw [h1, h3, h2]
  · simp only [List.foldl_cons, List.foldl_nil, nextCtx]
    decide

/-- 9. Two runs of rounds leave one profile exactly when their counts agree: unit action and no wrap. -/
theorem reached_profiles_tell_the_count (p0 : V3) (w w' : List (Fin 3 × Bool)) :
    reachProfile p0 w = reachProfile p0 w' ↔ roundCount w = roundCount w' := by
  constructor
  · intro H
    have h1 : reachProfile p0 w' (placeR p0 w) = true := by
      rw [← H, reachProfile_eq_true]
    rw [reachProfile_eq_true, placeR_coords, placeR_coords] at h1
    simp only [V3.mk.injEq] at h1
    obtain ⟨hx, hy, hz⟩ := h1
    funext i
    fin_cases i <;> simp <;> omega
  · intro hc
    funext q
    rw [Bool.eq_iff_iff, reachProfile_eq_true, reachProfile_eq_true, placeR_coords, placeR_coords, hc]

/-- 10. **The grid's end, read by makings at whole rounds.** Row 877's end with its three premises met: the
place object is the profile, so places are told apart by what they let run; the sentence at runs and record
108's condition are theorems. -/
theorem the_places_reached_by_rounds_read_by_makings_are_the_grid (p0 : V3) :
    ∃ e : {S : V3 → Bool // ∃ w, reachProfile p0 w = S} ≃ (Fin 3 → ℤ),
      e ⟨reachProfile p0 [], [], rfl⟩ = 0 ∧
      (∀ (i : Fin 3) (p q : {S : V3 → Bool // ∃ w, reachProfile p0 w = S}),
        q.1 = roundOnProfile (i, true) p.1 → e q = e p + Pi.single i 1) ∧
      ∀ (i : Fin 3) (p q : {S : V3 → Bool // ∃ w, reachProfile p0 w = S}),
        q.1 = roundOnProfile (i, false) p.1 → e q = e p - Pi.single i 1 := by
  refine APFSib.GridWithoutRulingA.the_places_the_runs_reach_are_the_grid_without_ruling_A
    roundOnProfile (reachProfile p0 []) (reachProfile p0) roundCount rfl (reachProfile_cons p0) roundCount_nil
    roundCount_cons (fun q S => S q) (fun S T h => funext h) ?_ ?_
  · intro k w w' H
    have hc : roundCount w = roundCount w' := funext fun i => congrFun H (i, true)
    rw [(reached_profiles_tell_the_count p0 w w').mpr hc]
  · intro w H
    rw [reached_profiles_tell_the_count, roundCount_nil] at H
    exact H

/-- 11. At whole rounds the place moved has three coordinates of one parity. -/
theorem whole_rounds_keep_one_parity (p0 : V3) (w : List (Fin 3 × Bool)) :
    ((placeR p0 w).x - p0.x - ((placeR p0 w).y - p0.y)) % 2 = 0 ∧
      ((placeR p0 w).x - p0.x - ((placeR p0 w).z - p0.z)) % 2 = 0 := by
  rw [placeR_coords]
  simp only
  omega

/-- 11. So one step along the first axis is reached by no run of rounds. -/
theorem one_step_along_the_first_axis_is_reached_by_no_run_of_rounds (p0 : V3) (w : List (Fin 3 × Bool)) :
    placeR p0 w ≠ ⟨p0.x + 1, p0.y, p0.z⟩ := by
  intro e
  have hp := whole_rounds_keep_one_parity p0 w
  rw [e] at hp
  simp only at hp
  omega

end APFOne.Rounds
