/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-15, pass 764; research, record 196)
name: APFOne_from_the_occupant_a_run_of_both_ways_is_open_exactly_when_the_two_ways_first_hops_fall_on_opposite_sides_and_after_that_each_way_runs_freely
title: From the occupant, a run of both ways is open exactly when the two ways' first hops fall on opposite sides,
 and after that each way runs freely
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-15 20:57 Pacific: "You pick it based on priorities and Best practice",
 on item 3 of this seat's order of 20:31: call 7, and the grid's end for the second way and for both ways, which
 pass 752 left open (MSG 442, section 4: "Mixed runs can close").
status: PROVED; research rows under record 196.
statement: (1) The two ways' hops commute, on every joint. (2) From the occupant's joint, a hop of either way finds
 that way on the hop's side. (3) Once the first way is found on a side, its own hops keep the joint among eight; a
 hop of the second way on the same side carries it to nothing, and on the other side finds both; (4) the same with
 the ways exchanged. (5) Once both are found, every hop keeps the joint among sixteen; none of these joints is
 nothing. (6) Once both are found every run is open; once one way is found on a side, a run is open exactly when the
 other way's first hop, if any, is on the other side. (7) So from the occupant a run of hops of both ways has every
 side open exactly when, if both ways hop, their first hops fall on opposite sides. (8) So every run of one way
 alone is open, for either way. (9) At whole rounds: a run is open exactly when the two ways' first rounds begin on
 opposite sides; for one round of each way, exactly when the two round letters' first sides differ. (10) Every joint
 reached keeps an open side for each way. (11) The joints reached are the occupant's and forty-eight others, all
 distinct. (12) Control: a hop of each way on one side closes; on opposite sides it is open.
note: What it means. The occupant's joint is perfectly anticorrelated in its first findings: both ways first hop
 along the second axis (pass 752 for the first way; for the second, by script, not typed here), and a run is open exactly when they are found on opposite sides. After that the joint holds
 one way's finding and the other's, and every later hop of either way is open. So the grid's end for the second way
 alone is pass 752's, by statement 8, and for both ways the runs that execute are exactly those whose first
 findings are opposite. Physics, by hand: this is a two-way singlet's anticorrelation along a common axis. WHAT IT
 DOES NOT SHOW. The place object for both ways (a pair of making profiles), its motion and unit action, are not
 typed here. Whether the counted grid end is read on runs that execute, as here, is for the Auditor and the author.
 Call 7 does not move. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed,
 or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheTwoWaysFirstFindingsTheSideOfAWaysFirstHopTheJointsTheOccupantsJointIsCarriedAmongByWhichWayIsFoundAndOnWhichSideAndARunOfWholeRoundsOfBothWays

set_option autoImplicit false

open APFPaper6 APFOne.TiedHops APFSib.MobiusOccupant.JointRuns

namespace APFOne.Findings

/-- 1. **The two ways' hops commute**, on every joint. -/
theorem the_two_ways_hops_commute (s t : Bool) (J : TwoWays.Joint2) :
    carriedFirst s (carriedSecond t J) = carriedSecond t (carriedFirst s J) := by
  obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩⟩ := J
  cases s <;> cases t <;>
    simp [carriedFirst, carriedSecond, TwoWaysGrid.swapJ, MarkWorld.partOn, MarkWorld.relay] <;> ring_nf <;> simp

/-- 2. **From the occupant's joint, a hop of either way finds that way on the hop's side.** -/
theorem from_the_occupant_a_hop_finds_its_way_on_its_side (s : Bool) :
    carriedBy true s TwoWays.singlet ∈ foundFirst s ∧ carriedBy false s TwoWays.singlet ∈ foundSecond s := by
  revert s; decide

/-- 3. **Once the first way is found on a side,** its own hops keep the joint there; a hop of the second way on the
same side carries it to nothing, and on the other side finds both. -/
theorem once_the_first_way_is_found (s : Bool) : ∀ J ∈ foundFirst s, ∀ x : Bool,
    carriedBy true x J ∈ foundFirst s ∧
      (x = s → carriedBy false x J = TwoWaysGrid.zeroJ) ∧ (x ≠ s → carriedBy false x J ∈ foundBoth) := by
  revert s; decide

/-- 4. **The same with the ways exchanged.** -/
theorem once_the_second_way_is_found (t : Bool) : ∀ J ∈ foundSecond t, ∀ x : Bool,
    carriedBy false x J ∈ foundSecond t ∧
      (x = t → carriedBy true x J = TwoWaysGrid.zeroJ) ∧ (x ≠ t → carriedBy true x J ∈ foundBoth) := by
  revert t; decide

/-- 5. **Once both ways are found, every hop of either way keeps the joint among the sixteen.** -/
theorem once_both_ways_are_found : ∀ J ∈ foundBoth, ∀ b x : Bool, carriedBy b x J ∈ foundBoth := by decide

/-- 5. None of these joints, and not the occupant's, is the joint of nothing. -/
theorem none_of_them_is_nothing : (∀ s, TwoWaysGrid.zeroJ ∉ foundFirst s) ∧ (∀ t, TwoWaysGrid.zeroJ ∉ foundSecond t) ∧
    TwoWaysGrid.zeroJ ∉ foundBoth ∧ TwoWays.singlet ≠ TwoWaysGrid.zeroJ := by decide

theorem ne_zero_of_mem {J : TwoWays.Joint2} {l : List TwoWays.Joint2} (hJ : J ∈ l)
    (hl : TwoWaysGrid.zeroJ ∉ l) : J ≠ TwoWaysGrid.zeroJ := by
  rintro rfl; exact hl hJ

theorem firstSideOf_nil (b : Bool) : firstSideOf b [] = none := rfl

theorem firstSideOf_cons (b c x : Bool) (r : List (Bool × Bool)) :
    firstSideOf b ((c, x) :: r) = if c = b then some x else firstSideOf b r := by
  unfold firstSideOf; cases c <;> cases b <;> simp [List.find?]

/-- 6. **Once both ways are found, every run is open.** -/
theorem once_both_are_found_every_run_is_open : ∀ (r : List (Bool × Bool)) (J : TwoWays.Joint2), J ∈ foundBoth → AllOpenJ J r := by
  intro r
  induction r with
  | nil => intro J _; trivial
  | cons h r ih =>
    intro J hJ
    obtain ⟨c, x⟩ := h
    have hm := once_both_ways_are_found J hJ c x
    exact ⟨ne_zero_of_mem hm none_of_them_is_nothing.2.2.1, ih _ hm⟩

/-- 6. **Once the first way is found on a side, a run is open exactly when the second way's first hop, if any,
is on the other side.** -/
theorem after_the_first_way_is_found_a_run_is_open_exactly_when_the_second_ways_first_hop_is_on_the_other_side (s : Bool) : ∀ (r : List (Bool × Bool)) (J : TwoWays.Joint2), J ∈ foundFirst s →
    (AllOpenJ J r ↔ firstSideOf false r ≠ some s) := by
  intro r
  induction r with
  | nil => intro J _; simp [AllOpenJ, firstSideOf_nil]
  | cons h r ih =>
    intro J hJ
    obtain ⟨c, x⟩ := h
    have hf := once_the_first_way_is_found s J hJ x
    cases c with
    | true =>
      have hm := hf.1
      rw [firstSideOf_cons]
      simp only [AllOpenJ, Bool.true_eq_false, if_false]
      rw [← ih _ hm]
      exact ⟨fun h => h.2, fun h => ⟨ne_zero_of_mem hm (none_of_them_is_nothing.1 s), h⟩⟩
    | false =>
      rw [firstSideOf_cons]
      simp only [AllOpenJ, if_true]
      by_cases hx : x = s
      · subst hx
        simp [hf.2.1 rfl]
      · have hm := hf.2.2 hx
        simp only [ne_eq, Option.some.injEq, hx, not_false_eq_true, iff_true]
        exact ⟨ne_zero_of_mem hm none_of_them_is_nothing.2.2.1, once_both_are_found_every_run_is_open r _ hm⟩

/-- 6. The same with the ways exchanged. -/
theorem after_the_second_way_is_found_a_run_is_open_exactly_when_the_first_ways_first_hop_is_on_the_other_side (t : Bool) : ∀ (r : List (Bool × Bool)) (J : TwoWays.Joint2), J ∈ foundSecond t →
    (AllOpenJ J r ↔ firstSideOf true r ≠ some t) := by
  intro r
  induction r with
  | nil => intro J _; simp [AllOpenJ, firstSideOf_nil]
  | cons h r ih =>
    intro J hJ
    obtain ⟨c, x⟩ := h
    have hf := once_the_second_way_is_found t J hJ x
    cases c with
    | false =>
      have hm := hf.1
      rw [firstSideOf_cons]
      simp only [AllOpenJ, Bool.false_eq_true, if_false]
      rw [← ih _ hm]
      exact ⟨fun h => h.2, fun h => ⟨ne_zero_of_mem hm (none_of_them_is_nothing.2.1 t), h⟩⟩
    | true =>
      rw [firstSideOf_cons]
      simp only [AllOpenJ, if_true]
      by_cases hx : x = t
      · subst hx
        simp [hf.2.1 rfl]
      · have hm := hf.2.2 hx
        simp only [ne_eq, Option.some.injEq, hx, not_false_eq_true, iff_true]
        exact ⟨ne_zero_of_mem hm none_of_them_is_nothing.2.2.1, once_both_are_found_every_run_is_open r _ hm⟩

theorem allOpen_cons {J : TwoWays.Joint2} {c x : Bool} {r : List (Bool × Bool)}
    (h : carriedBy c x J ≠ TwoWaysGrid.zeroJ) : AllOpenJ J ((c, x) :: r) ↔ AllOpenJ (carriedBy c x J) r :=
  ⟨fun h' => h'.2, fun h' => ⟨h, h'⟩⟩

/-- 7. **From the occupant, a run of hops of both ways has every side open exactly when, if both ways hop, the two
ways' first hops fall on opposite sides.** -/
theorem from_the_occupant_a_run_of_both_ways_is_open_exactly_when_the_two_ways_first_hops_fall_on_opposite_sides (r : List (Bool × Bool)) :
    AllOpenJ TwoWays.singlet r ↔
      ∀ s t : Bool, firstSideOf true r = some s → firstSideOf false r = some t → s ≠ t := by
  cases r with
  | nil => simp [AllOpenJ, firstSideOf_nil]
  | cons h r =>
    obtain ⟨c, x⟩ := h
    cases c with
    | true =>
      have hm := (from_the_occupant_a_hop_finds_its_way_on_its_side x).1
      rw [allOpen_cons (ne_zero_of_mem hm (none_of_them_is_nothing.1 x)), after_the_first_way_is_found_a_run_is_open_exactly_when_the_second_ways_first_hop_is_on_the_other_side x r _ hm,
        firstSideOf_cons, firstSideOf_cons]
      simp only [if_true, Bool.true_eq_false, if_false]
      constructor
      · intro h s t hs ht
        rw [Option.some.injEq] at hs
        subst hs
        rintro rfl
        exact h ht
      · intro h ht
        exact h x x rfl ht rfl
    | false =>
      have hm := (from_the_occupant_a_hop_finds_its_way_on_its_side x).2
      rw [allOpen_cons (ne_zero_of_mem hm (none_of_them_is_nothing.2.1 x)), after_the_second_way_is_found_a_run_is_open_exactly_when_the_first_ways_first_hop_is_on_the_other_side x r _ hm,
        firstSideOf_cons, firstSideOf_cons]
      simp only [if_true, Bool.false_eq_true, if_false]
      constructor
      · intro h s t hs ht
        rw [Option.some.injEq] at ht
        subst ht
        rintro rfl
        exact h hs
      · intro h hs
        exact h x x hs rfl rfl

theorem no_hop_of_the_other_way (b : Bool) : ∀ r : List (Bool × Bool), (∀ h ∈ r, h.1 = b) →
    firstSideOf (!b) r = none := by
  intro r
  induction r with
  | nil => intro _; rfl
  | cons h r ih =>
    intro hr
    obtain ⟨c, x⟩ := h
    have hc : c = b := hr (c, x) (List.mem_cons_self ..)
    subst hc
    rw [firstSideOf_cons]
    cases c <;> simp only [Bool.not_true, Bool.not_false, Bool.true_eq_false, Bool.false_eq_true, if_false] <;>
      exact ih (fun h' hh' => hr h' (List.mem_cons_of_mem _ hh'))

/-- 8. **So every run of one way alone, from the occupant, is open**, for either way. -/
theorem every_run_of_one_way_alone_from_the_occupant_is_open (b : Bool) (r : List (Bool × Bool))
    (hr : ∀ h ∈ r, h.1 = b) : AllOpenJ TwoWays.singlet r := by
  rw [from_the_occupant_a_run_of_both_ways_is_open_exactly_when_the_two_ways_first_hops_fall_on_opposite_sides]
  intro s t hs ht
  have hn := no_hop_of_the_other_way b r hr
  cases b with
  | true => rw [Bool.not_true] at hn; rw [hn] at ht; cases ht
  | false => rw [Bool.not_false] at hn; rw [hn] at hs; cases hs

theorem firstSideOf_roundsOf_cons (b c : Bool) (h : Fin 3 × Bool) (w : List (Bool × Fin 3 × Bool)) :
    firstSideOf b (roundsOf ((c, h) :: w)) =
      if c = b then some (APFOne.Rounds.roundSign h).1 else firstSideOf b (roundsOf w) := by
  simp only [roundsOf, roundHops, List.cons_append, List.nil_append]
  rw [firstSideOf_cons, firstSideOf_cons, firstSideOf_cons]
  by_cases hc : c = b <;> simp [hc]

/-- 9. **At whole rounds: one round of each way, from the occupant, is open exactly when the two round letters'
first sides differ**; in general, by statement 7 and the lemma above, exactly when the two ways' first rounds begin
on opposite sides. -/
theorem one_round_of_each_way_is_open_exactly_when_the_two_rounds_begin_on_opposite_sides
    (h h' : Fin 3 × Bool) :
    AllOpenJ TwoWays.singlet (roundsOf [(true, h), (false, h')]) ↔
      (APFOne.Rounds.roundSign h).1 ≠ (APFOne.Rounds.roundSign h').1 := by
  rw [from_the_occupant_a_run_of_both_ways_is_open_exactly_when_the_two_ways_first_hops_fall_on_opposite_sides,
    firstSideOf_roundsOf_cons, firstSideOf_roundsOf_cons, firstSideOf_roundsOf_cons, firstSideOf_roundsOf_cons]
  simp only [if_true, Bool.true_eq_false, Bool.false_eq_true, if_false, Option.some.injEq]
  constructor
  · intro hh; exact hh _ _ rfl rfl
  · rintro hne s t rfl rfl; exact hne

/-- 10. **Every joint reached keeps an open side for each way.** -/
theorem every_joint_reached_keeps_an_open_side_for_each_way :
    (∀ b : Bool, ∃ x : Bool, carriedBy b x TwoWays.singlet ≠ TwoWaysGrid.zeroJ) ∧
    (∀ s : Bool, ∀ J ∈ foundFirst s, ∀ b : Bool, ∃ x : Bool, carriedBy b x J ≠ TwoWaysGrid.zeroJ) ∧
    (∀ t : Bool, ∀ J ∈ foundSecond t, ∀ b : Bool, ∃ x : Bool, carriedBy b x J ≠ TwoWaysGrid.zeroJ) ∧
    (∀ J ∈ foundBoth, ∀ b : Bool, ∃ x : Bool, carriedBy b x J ≠ TwoWaysGrid.zeroJ) := by
  decide

/-- 11. **The joints reached are the occupant's and forty-eight others, all distinct.** -/
theorem the_joints_reached_are_the_occupants_and_forty_eight_others :
    (foundFirst true ++ foundFirst false ++ foundSecond true ++ foundSecond false ++ foundBoth).Nodup ∧
    TwoWays.singlet ∉ (foundFirst true ++ foundFirst false ++ foundSecond true ++ foundSecond false ++ foundBoth) ∧
    (foundFirst true ++ foundFirst false ++ foundSecond true ++ foundSecond false ++ foundBoth).length = 48 := by
  decide

/-- 12. **Control.** A hop of each way on one side, from the occupant, closes; on opposite sides it is open. -/
theorem control_one_side_closes_opposite_sides_are_open :
    ¬ AllOpenJ TwoWays.singlet [(true, true), (false, true)] ∧
      AllOpenJ TwoWays.singlet [(true, true), (false, false)] := by
  simp only [from_the_occupant_a_run_of_both_ways_is_open_exactly_when_the_two_ways_first_hops_fall_on_opposite_sides,
    firstSideOf_cons, firstSideOf_nil]
  simp

end APFOne.Findings
