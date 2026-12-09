/-
name: Thm_APFSib_a_side_check_in_Seekers_tree_no_weight_of_a_joint_sees_the_coupled_knock_at_any_phase_the_unit_gains_are_the_four_turns_and_the_gain_there_and_back_is_the_same_in_every_frame
seat: Sib (session EthanBrooke-01WrrBvt), 3 December 2026.

THIS FILE IMPORTS SEEKER'S PINNED LIBRARY (`TwistedExchange`, `CommonFlipRepair`), SEATED IN THIS SEAT'S
TREE AS THE SIDE LIBRARY `SeekerSide`. IT IS A SIDE CHECK FOR THIS SEAT'S TREE ALONE. IT IS NOT FOR THE
MASTER TREE OR THE SPINE (records 95 and 96 of 2 December stand), unless the author says otherwise.

What it sets side by side, in Seeker's world of record.

The phase.  Seeker's coupled knock turns the joint at every pair of places by the grid's unit, which is
Seeker's gain nought-one at a joint and the common quarter turn of a joint. So the weight of the joint at
every pair of places is the same after any number of coupled knocks, though the knock moves every joint
that is not nought. With Seeker's two results, at every
phase three things are the same at a place: the weight of the joint, what can be found at the meeting, and
whether the writer runs. This is the sentence "no count sees the common knock" holding of these counts in
Seeker's world. It is not that sentence for every count after every process, and it derives nothing.

The link.  The unit gains are exactly the four turns. There and back with two gains scales the joint at
the first port by the second gain times the reverse of the first. That gain there and back is the same in
every pair of unit frames, while by Seeker's result the gain one way is carried over by the frames. With
both ends turned alike nothing is carried over. With one end alone turned a quarter, the old gain serves
only when it is nought. A control: the weight at a port after one exchange is the same for every unit
gain, so that weight is not where a link is seen.

No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import TwistedExchange
import CommonFlipRepair
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.TurnWriter APFOne.TwistedExchange

namespace APFSib.SeekerJoinTwo

/-- Seeker's gain nought-one at a joint is the grid's turn of the joint, and that is the common quarter
turn of the joint. -/
theorem Seekers_gain_nought_one_at_a_joint_is_the_grids_turn_of_the_joint_and_the_common_quarter_turn_of_the_joint
    (j : APFPaper6.TwoWays.Joint2) :
    APFOne.CornerScalar.joint (0, 1) j = APFOne.turnJ j ∧ APFOne.turnJ j = APFPaper6.TwoWays.jquarter j := by
  rcases j with ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩
  constructor
  · simp [APFOne.CornerScalar.joint, APFOne.CornerScalar.num, APFOne.turnJ, APFOne.uTurn,
      APFPaper6.TwoWays.cmul, turnInPlace, qmul]
  · simp [APFOne.turnJ, APFOne.uTurn, APFPaper6.TwoWays.jquarter, APFPaper6.TwoWays.quarter,
      turnInPlace, qmul]

/-- A coupled knock turns the joint at every pair of places. -/
theorem a_coupled_knock_turns_the_joint_at_every_pair_of_places
    (p q : V3) (x : APFOne.St APFOne.gTwo) :
    (APFOne.act knock x).1.2 p q = APFOne.turnJ (x.1.2 p q) := rfl

/-- The grid's turn of a joint keeps the joint's weight, by Seeker's theorem on a scaled weight. -/
theorem the_grids_turn_of_a_joint_keeps_its_weight (j : APFPaper6.TwoWays.Joint2) :
    APFPaper6.TwoWays.jweight (APFOne.turnJ j) = APFPaper6.TwoWays.jweight j := by
  rw [← (Seekers_gain_nought_one_at_a_joint_is_the_grids_turn_of_the_joint_and_the_common_quarter_turn_of_the_joint j).1]
  have h := weight_scaled (0, 1) j
  have e : normSq ((0, 1) : Gain) = 1 := by norm_num [normSq]
  rw [e, one_mul] at h
  exact h

/-- The grid's turn of a joint is that joint only when the joint is nought. So a coupled knock moves
every joint that is not nought, and by the theorem above no weight of a joint sees it. -/
theorem the_grids_turn_of_a_joint_is_that_joint_only_when_the_joint_is_nought
    (j : APFPaper6.TwoWays.Joint2) : APFOne.turnJ j = j ↔ j = zeroJ := by
  rcases j with ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩
  simp only [APFOne.turnJ, APFOne.uTurn, turnInPlace, qmul, zeroJ, Prod.mk.injEq, Num4.mk.injEq]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7, h8⟩⟩
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> omega
  · rintro ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7, h8⟩⟩
    subst h1 h2 h3 h4 h5 h6 h7 h8
    simp

/-- After any number of coupled knocks the weight of the joint at every pair of places is the same. -/
theorem after_any_number_of_coupled_knocks_the_weight_of_the_joint_at_every_pair_of_places_is_the_same
    (n : Nat) (p q : V3) (x : APFOne.St APFOne.gTwo) :
    APFPaper6.TwoWays.jweight ((orbit n x).1.2 p q) = APFPaper6.TwoWays.jweight (x.1.2 p q) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have h : orbit (n + 1) x = orbit n (APFOne.act knock x) := rfl
    rw [h, ih (APFOne.act knock x), a_coupled_knock_turns_the_joint_at_every_pair_of_places,
      the_grids_turn_of_a_joint_keeps_its_weight]

/-- At every phase three things are the same at a place: the weight of the joint, what can be found at
the meeting (Seeker's theorem), and whether the writer runs (Seeker's theorem). -/
theorem at_every_phase_the_joints_weight_what_can_be_found_at_the_meeting_and_whether_the_writer_runs_are_the_same
    (n : Nat) (p : V3) (x : APFOne.St APFOne.gTwo) (s t : Bool) :
    APFPaper6.TwoWays.jweight ((orbit n x).1.2 p p) = APFPaper6.TwoWays.jweight (x.1.2 p p) ∧
    (outcomes p (orbit n x) s t ↔ outcomes p x s t) ∧
    (APFOne.runs (writer p) (orbit n x) ↔ APFOne.runs (writer p) x) :=
  ⟨after_any_number_of_coupled_knocks_the_weight_of_the_joint_at_every_pair_of_places_is_the_same n p p x,
    same_outcomes_at_every_phase p x s t n, guard_at_every_phase n p x⟩

/-- The unit gains are exactly the four turns. -/
theorem the_unit_gains_are_exactly_the_four_turns (u : Gain) :
    unit u ↔ u = (1, 0) ∨ u = (0, 1) ∨ u = (-1, 0) ∨ u = (0, -1) := by
  rcases u with ⟨a, b⟩
  constructor
  · intro hu
    have h : a ^ 2 + b ^ 2 = 1 := hu
    have ha1 : a ≤ 1 := by nlinarith [sq_nonneg b, sq_nonneg (a - 1)]
    have ha2 : -1 ≤ a := by nlinarith [sq_nonneg b, sq_nonneg (a + 1)]
    have hb1 : b ≤ 1 := by nlinarith [sq_nonneg a, sq_nonneg (b - 1)]
    have hb2 : -1 ≤ b := by nlinarith [sq_nonneg a, sq_nonneg (b + 1)]
    interval_cases a <;> interval_cases b <;> simp_all
  · rintro (h | h | h | h) <;> rw [h] <;> norm_num [unit, normSq]

/-- There and back with two gains: the joint at the first port is scaled by the second gain times the
reverse of the first. -/
theorem there_and_back_with_two_gains_scales_the_joint_at_the_first_port_by_the_second_gain_times_the_reverse_of_the_first
    (u v : Gain) (x : APFOne.PortExchange.PairState) :
    atPort (exchange v (exchange u x)).1 = APFOne.CornerScalar.joint (mul v (conj u)) (atPort x.1) := by
  rw [(transferred v (exchange u x)).1, (transferred u x).2]
  generalize atPort x.1 = j
  rcases j with ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩
  simp only [APFOne.CornerScalar.joint, APFOne.CornerScalar.num, APFPaper6.TwoWays.cmul, mul, conj]
  refine Prod.ext ?_ ?_ <;> simp only [Num4.mk.injEq] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- The gain there and back is the same in every pair of unit frames. -/
theorem the_gain_there_and_back_is_the_same_in_every_pair_of_unit_frames
    (l r u v : Gain) (hl : unit l) (hr : unit r) :
    mul (transported l v r) (conj (transported l u r)) = mul v (conj u) := by
  have h1 : l.1 ^ 2 + l.2 ^ 2 = 1 := hl
  have h2 : r.1 ^ 2 + r.2 ^ 2 = 1 := hr
  refine Prod.ext ?_ ?_
  · simp only [transported, mul, conj]
    linear_combination (v.1 * u.1 + v.2 * u.2) * ((r.1 ^ 2 + r.2 ^ 2) * h1 + h2)
  · simp only [transported, mul, conj]
    linear_combination (v.2 * u.1 - v.1 * u.2) * ((r.1 ^ 2 + r.2 ^ 2) * h1 + h2)

/-- There and back in turned frames, each gain carried over, is the frames' turn of there and back. By
Seeker's theorem on independent frames, used twice. -/
theorem there_and_back_in_turned_frames_with_each_gain_carried_over_is_the_frames_turn_of_there_and_back
    (l r u v : Gain) (hl : unit l) (hr : unit r) (x : APFOne.PortExchange.PairState) :
    exchange (transported l v r) (exchange (transported l u r) (gauges l r x)) =
      gauges l r (exchange v (exchange u x)) := by
  rw [independent_frames u l r hl hr x, independent_frames v l r hl hr (exchange u x)]

/-- With both ends turned by one unit gain, the gain carried over is the gain itself. -/
theorem with_both_ends_turned_by_one_unit_gain_the_gain_carried_over_is_the_gain_itself
    (g k : Gain) (hg : unit g) : transported g k g = k := by
  have h : g.1 ^ 2 + g.2 ^ 2 = 1 := hg
  refine Prod.ext ?_ ?_
  · simp only [transported, mul, conj]; linear_combination k.1 * h
  · simp only [transported, mul, conj]; linear_combination k.2 * h

/-- With one end alone turned a quarter, the gain carried over is the old gain only when it is nought. -/
theorem with_one_end_alone_turned_a_quarter_the_gain_carried_over_is_the_old_gain_only_when_it_is_nought
    (k : Gain) : transported (0, 1) k (1, 0) = k ↔ k = (0, 0) := by
  rcases k with ⟨a, b⟩
  simp only [transported, mul, conj, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> omega
  · rintro ⟨h1, h2⟩
    subst h1 h2
    constructor <;> rfl

/-- A control. By Seeker's theorem on what is conserved, the weight at a port after one exchange is the
same for every unit gain. So that weight is not where a link is seen. -/
theorem the_weight_at_a_port_after_one_exchange_is_the_same_for_every_unit_gain
    (u v : Gain) (hu : unit u) (hv : unit v) (x : APFOne.PortExchange.PairState) :
    APFPaper6.TwoWays.jweight (atPort (exchange u x).1) = APFPaper6.TwoWays.jweight (atPort (exchange v x).1) ∧
    APFPaper6.TwoWays.jweight (atPort (exchange u x).2) = APFPaper6.TwoWays.jweight (atPort (exchange v x).2) := by
  obtain ⟨a1, a2⟩ := conserved u hu x
  obtain ⟨b1, b2⟩ := conserved v hv x
  exact ⟨a1.trans b1.symm, a2.trans b2.symm⟩

end APFSib.SeekerJoinTwo
