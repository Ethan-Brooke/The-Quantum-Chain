/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-13; research for the tree under record 196)
name: APFSib_the_joint_field_after_ticks_of_both_ways_is_the_sum_over_runs_of_both_ways_each_carries_a_joint_to_a_pair_of_places_each_moved_by_its_own_hops
title: The joint field after ticks of both ways is the sum over runs of both ways; each run carries a joint to a
 pair of places, each way's place moved by its own hops
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 19:46: "Yes", to this seat's question of 19:42 (the joint field as runs of both
 ways next). Used: the tied grid (APFPaper6.TiedGrid: act, Fr.tick1, Fr.tick2, Fr.mkPair); the joint field
 (APFPaper6.TwoWaysGrid: tickFirst, tickSecond, swapJ, onlyAtJ, madePairF, gainPair); this packet's twenty-seventh
 file (the exchange adds; each way's tick of the joint field adds), twenty-eighth files (a tick is two hops; a hop
 adds and carries a number at one place to one place; the place a run reaches) and twenty-ninth definition file.
 Basis line: built against master 76b2c9b, BASIS 58; bears on G′'s correspondence, record 156's exit (ii) and
 call 7 at the grid; no counted end imports it.
status: PROVED for the definitions supplied. Nothing here is an input.
statement: in words.
 1. (each_ways_tick_is_the_sum_of_its_two_hops) Each way's tick of the joint field is the sum of that way's two hops.
 2. (each_ways_hop_adds, a_joint_run_adds_and_so_do_joint_ticks) Each way's hop, a run of hops of both ways, and
    ticks of both ways add.
 3. (the_joint_field_after_ticks_is_the_sum_over_runs_of_both_ways) So the joint field after ticks of both ways is
    the sum, over every run of hops along them, of that run's joint field.
 4. (a_hop_of_nothing_is_nothing, a_first_way_hop_carries_a_joint_at_one_pair_of_places,
    a_second_way_hop_carries_a_joint_at_one_pair_of_places) A hop of one way carries a joint held at one pair of
    places to one pair of places: that way's place moves, the other's stays.
 5. (a_joint_run_carries_a_joint_at_one_pair_of_places_to_the_pair_it_reaches) So a run of hops of both ways carries
    a joint held at one pair of places to the one pair it reaches.
 6. (each_ways_place_is_moved_by_its_own_hops,
    two_joint_runs_reach_one_pair_of_places_exactly_when_each_ways_hops_have_one_oriented_multiplicity) Each way's
    place is its start moved by its own hops alone. Two runs reach one pair of places exactly when each way's hops
    have one oriented multiplicity.
 7. (the_tied_grids_ticks_and_the_pairs_making_are_these,
    after_the_pairs_making_ticks_of_both_ways_give_the_sum_over_runs_each_way_moved_by_its_own_hops) The tied
    grid's ticks are these ticks, and its making of the pair's mark leaves the joint at one pair of places, both at
    the place made. So ticks of both ways after it give the sum over runs of both ways, each run's joint held at
    the pair of places its own hops reach.
note: What it shows. The tied grid's joint field, where the one world's "in step" is said, is a family read off the
 world's own runs of both ways, as packet 28 showed for one way's field. After the pair's making the two ways start
 at one place, tied; each run carries the joint to a pair of places, each way's place fixed by the oriented
 multiplicity of its own hops; the joint field holds only the sum at each pair of places. Not by this file: that
 the world's B01 places are these places; what the joint carried by a run is, read as rings; any reading of a joint
 number as a probability. It bears on record 156's exit (ii), whose reading is the author's. No lane. No claim that
 the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5,
 or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_AHopOfEitherWayOnTheJointFieldARunOfHopsOfBothWaysItsJointFieldThePairOfPlacesItReachesAndWhatItCarries
import Theorems.Thm_APFSib_the_field_after_ticks_is_the_sum_over_runs_of_hops_each_run_carries_a_number_to_the_place_its_oriented_multiplicity_reaches_and_two_runs_can_cancel

set_option autoImplicit false

namespace APFSib.MobiusOccupant.JointRuns

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.TwoWaysGrid APFSib.MobiusOccupant.SumOverRuns
open APFSib.MobiusOccupant.TheFieldKeepsTheSum

/-- 1. Each way's tick of the joint field is the sum of that way's two hops. -/
theorem each_ways_tick_is_the_sum_of_its_two_hops (k : Fin 3) (Ψ : JField) :
    tickFirst k Ψ = hopFirst k true Ψ + hopFirst k false Ψ ∧
      tickSecond k Ψ = hopSecond k true Ψ + hopSecond k false Ψ := by
  constructor
  · funext p q
    simp only [tickFirst, hopFirst, Pi.add_apply, a_tick_is_the_sum_of_its_two_hops]
    rw [← Prod.mk_add_mk, the_exchange_adds]
  · funext p q
    simp only [tickSecond, hopSecond, Pi.add_apply, a_tick_is_the_sum_of_its_two_hops, Prod.mk_add_mk]

/-- 2. Each way's hop of the joint field adds. -/
theorem each_ways_hop_adds (k : Fin 3) (s : Bool) (Ψ Φ : JField) :
    hopFirst k s (Ψ + Φ) = hopFirst k s Ψ + hopFirst k s Φ ∧ hopSecond k s (Ψ + Φ) = hopSecond k s Ψ + hopSecond k s Φ := by
  constructor
  · funext p q
    have h1 : (fun p' => (swapJ (Ψ p' q + Φ p' q)).1) = (fun p' => (swapJ (Ψ p' q)).1) + (fun p' => (swapJ (Φ p' q)).1) := by
      funext p'; simp only [Pi.add_apply, the_exchange_adds, Prod.fst_add]
    have h2 : (fun p' => (swapJ (Ψ p' q + Φ p' q)).2) = (fun p' => (swapJ (Ψ p' q)).2) + (fun p' => (swapJ (Φ p' q)).2) := by
      funext p'; simp only [Pi.add_apply, the_exchange_adds, Prod.snd_add]
    simp only [hopFirst, Pi.add_apply]
    rw [h1, h2, a_hop_adds, a_hop_adds, Pi.add_apply, Pi.add_apply, ← Prod.mk_add_mk, the_exchange_adds]
  · funext p q
    have h1 : (fun q' => (Ψ p q' + Φ p q').1) = (fun q' => (Ψ p q').1) + (fun q' => (Φ p q').1) := by
      funext q'; simp only [Pi.add_apply, Prod.fst_add]
    have h2 : (fun q' => (Ψ p q' + Φ p q').2) = (fun q' => (Ψ p q').2) + (fun q' => (Φ p q').2) := by
      funext q'; simp only [Pi.add_apply, Prod.snd_add]
    simp only [hopSecond, Pi.add_apply]
    rw [h1, h2, a_hop_adds, a_hop_adds, Pi.add_apply, Pi.add_apply, Prod.mk_add_mk]

/-- 2. A run of hops of both ways adds, and so do ticks of both ways. -/
theorem a_joint_run_adds_and_so_do_joint_ticks (Ψ Φ : JField) :
    (∀ r : List (Bool × Fin 3 × Bool), jointRunField r (Ψ + Φ) = jointRunField r Ψ + jointRunField r Φ) ∧
      ∀ ts : List (Bool × Fin 3), jointTicks ts (Ψ + Φ) = jointTicks ts Ψ + jointTicks ts Φ := by
  constructor
  · intro r
    induction r generalizing Ψ Φ with
    | nil => rfl
    | cons h r ih =>
      simp only [jointRunField, hopJ]
      split_ifs
      · rw [(each_ways_hop_adds _ _ Ψ Φ).1, ih]
      · rw [(each_ways_hop_adds _ _ Ψ Φ).2, ih]
  · intro ts
    induction ts generalizing Ψ Φ with
    | nil => rfl
    | cons t ts ih =>
      simp only [jointTicks, tickJ]
      split_ifs
      · rw [(each_ways_tick_of_the_joint_field_adds _ Ψ Φ).1, ih]
      · rw [(each_ways_tick_of_the_joint_field_adds _ Ψ Φ).2, ih]

/-- 3. So the joint field after ticks of both ways is the sum, over every run of hops along them, of that run's
joint field. -/
theorem the_joint_field_after_ticks_is_the_sum_over_runs_of_both_ways (ts : List (Bool × Fin 3)) (Ψ : JField) :
    jointTicks ts Ψ = ((jointRunsAlong ts).map (fun r => jointRunField r Ψ)).sum := by
  induction ts generalizing Ψ with
  | nil => simp [jointTicks, jointRunsAlong, jointRunField]
  | cons t ts ih =>
    obtain ⟨w, k⟩ := t
    simp only [jointTicks, jointRunsAlong, List.map_append, List.map_map, List.sum_append]
    have e : tickJ (w, k) Ψ = hopJ (w, k, true) Ψ + hopJ (w, k, false) Ψ := by
      cases w
      · exact (each_ways_tick_is_the_sum_of_its_two_hops k Ψ).2
      · exact (each_ways_tick_is_the_sum_of_its_two_hops k Ψ).1
    rw [e, (a_joint_run_adds_and_so_do_joint_ticks _ _).2, ih, ih]
    rfl

/-- 4. A field of nothing stays nothing under a hop. -/
theorem a_hop_of_nothing_is_nothing (k : Fin 3) (s : Bool) :
    hop k s (fun _ => (⟨0, 0, 0, 0⟩ : Num4)) = fun _ => ⟨0, 0, 0, 0⟩ := by
  funext p
  exact nothing_stays_nothing s

/-- 4. A hop of the first way carries a joint held at one pair of places to one pair of places: the first way's
place moves, the second's stays. -/
theorem a_first_way_hop_carries_a_joint_at_one_pair_of_places (k : Fin 3) (s : Bool) (p0 q0 : V3)
    (J : APFPaper6.TwoWays.Joint2) :
    hopFirst k s (onlyAtJ p0 q0 J) = onlyAtJ (if s then ahead k p0 else behind k p0) q0 (carriedFirst s J) := by
  funext p q
  by_cases hq : q = q0
  · subst hq
    have e1 : (fun p' => (swapJ (onlyAtJ p0 q J p' q)).1) = onlyAt p0 (swapJ J).1 := by
      funext p'; simp only [onlyAtJ, onlyAt, and_true]; split_ifs <;> rfl
    have e2 : (fun p' => (swapJ (onlyAtJ p0 q J p' q)).2) = onlyAt p0 (swapJ J).2 := by
      funext p'; simp only [onlyAtJ, onlyAt, and_true]; split_ifs <;> rfl
    simp only [hopFirst, e1, e2, a_hop_carries_a_number_at_one_place_to_one_place]
    simp only [onlyAt, onlyAtJ, and_true]
    split_ifs <;> rfl
  · have e1 : (fun p' => (swapJ (onlyAtJ p0 q0 J p' q)).1) = fun _ => ⟨0, 0, 0, 0⟩ := by
      funext p'; simp only [onlyAtJ, hq, and_false, if_false]; rfl
    have e2 : (fun p' => (swapJ (onlyAtJ p0 q0 J p' q)).2) = fun _ => ⟨0, 0, 0, 0⟩ := by
      funext p'; simp only [onlyAtJ, hq, and_false, if_false]; rfl
    simp only [hopFirst, e1, e2, a_hop_of_nothing_is_nothing]
    simp only [onlyAtJ, hq, and_false, if_false]
    rfl

/-- 4. A hop of the second way carries a joint held at one pair of places to one pair of places: the second way's
place moves, the first's stays. -/
theorem a_second_way_hop_carries_a_joint_at_one_pair_of_places (k : Fin 3) (s : Bool) (p0 q0 : V3)
    (J : APFPaper6.TwoWays.Joint2) :
    hopSecond k s (onlyAtJ p0 q0 J) = onlyAtJ p0 (if s then ahead k q0 else behind k q0) (carriedSecond s J) := by
  funext p q
  by_cases hp : p = p0
  · subst hp
    have e1 : (fun q' => (onlyAtJ p q0 J p q').1) = onlyAt q0 J.1 := by
      funext q'; simp only [onlyAtJ, onlyAt, true_and]; split_ifs <;> rfl
    have e2 : (fun q' => (onlyAtJ p q0 J p q').2) = onlyAt q0 J.2 := by
      funext q'; simp only [onlyAtJ, onlyAt, true_and]; split_ifs <;> rfl
    simp only [hopSecond, e1, e2, a_hop_carries_a_number_at_one_place_to_one_place]
    simp only [onlyAt, onlyAtJ, true_and]
    split_ifs <;> rfl
  · have e1 : (fun q' => (onlyAtJ p0 q0 J p q').1) = fun _ => ⟨0, 0, 0, 0⟩ := by
      funext q'; simp only [onlyAtJ, hp, false_and, if_false]; rfl
    have e2 : (fun q' => (onlyAtJ p0 q0 J p q').2) = fun _ => ⟨0, 0, 0, 0⟩ := by
      funext q'; simp only [onlyAtJ, hp, false_and, if_false]; rfl
    simp only [hopSecond, e1, e2, a_hop_of_nothing_is_nothing]
    simp only [onlyAtJ, hp, false_and, if_false]
    rfl

/-- 5. A run of hops of both ways carries a joint held at one pair of places to the one pair it reaches. -/
theorem a_joint_run_carries_a_joint_at_one_pair_of_places_to_the_pair_it_reaches (r : List (Bool × Fin 3 × Bool))
    (p0 q0 : V3) (J : APFPaper6.TwoWays.Joint2) :
    jointRunField r (onlyAtJ p0 q0 J) =
      onlyAtJ (jointReach r (p0, q0)).1 (jointReach r (p0, q0)).2 (jointCarried r J) := by
  induction r generalizing p0 q0 J with
  | nil => rfl
  | cons h r ih =>
    obtain ⟨w, k, s⟩ := h
    cases w
    · simp only [jointRunField, hopJ, jointReach, jointCarried, Bool.false_eq_true, if_false]
      rw [a_second_way_hop_carries_a_joint_at_one_pair_of_places, ih]
    · simp only [jointRunField, hopJ, jointReach, jointCarried, if_true]
      rw [a_first_way_hop_carries_a_joint_at_one_pair_of_places, ih]

/-- 6. Each way's place, after a run of hops of both ways, is that way's start moved by its own hops alone. -/
theorem each_ways_place_is_moved_by_its_own_hops (r : List (Bool × Fin 3 × Bool)) (c : V3 × V3) :
    jointReach r c = (reach (hopsOf true r) c.1, reach (hopsOf false r) c.2) := by
  induction r generalizing c with
  | nil => rfl
  | cons h r ih =>
    obtain ⟨w, k, s⟩ := h
    cases w
    · simp only [jointReach, hopsOf, List.filterMap_cons, Bool.false_eq_true, if_false, if_true, reach] at ih ⊢
      rw [ih]
    · simp only [jointReach, hopsOf, List.filterMap_cons, Bool.true_eq_false, if_false, if_true, reach] at ih ⊢
      rw [ih]

/-- 6. So two runs of hops of both ways reach one pair of places exactly when each way's hops have one oriented
multiplicity. -/
theorem two_joint_runs_reach_one_pair_of_places_exactly_when_each_ways_hops_have_one_oriented_multiplicity
    (r r' : List (Bool × Fin 3 × Bool)) (c : V3 × V3) :
    jointReach r c = jointReach r' c ↔
      APFOriented.omult revHop (hopDrawing (hopsOf true r)) = APFOriented.omult revHop (hopDrawing (hopsOf true r')) ∧
        APFOriented.omult revHop (hopDrawing (hopsOf false r)) = APFOriented.omult revHop (hopDrawing (hopsOf false r')) := by
  rw [each_ways_place_is_moved_by_its_own_hops, each_ways_place_is_moved_by_its_own_hops, Prod.mk.injEq,
    two_runs_of_hops_reach_one_place_exactly_when_their_drawings_have_one_oriented_multiplicity,
    two_runs_of_hops_reach_one_place_exactly_when_their_drawings_have_one_oriented_multiplicity]

/-- 7. The tied grid's ticks are these ticks, and its making of the pair's mark leaves this field. -/
theorem the_tied_grids_ticks_and_the_pairs_making_are_these (c : APFPaper6.TiedGrid.Ctx) (p : V3) (u : Bool)
    (x : APFPaper6.TiedGrid.St) :
    (APFPaper6.TiedGrid.act (APFPaper6.TiedGrid.Fr.tick1 c) x).2 = tickJ (true, c.1 + 1) x.2 ∧
      (APFPaper6.TiedGrid.act (APFPaper6.TiedGrid.Fr.tick2 c) x).2 = tickJ (false, c.2 + 1) x.2 ∧
      (APFPaper6.TiedGrid.act (APFPaper6.TiedGrid.Fr.mkPair c p u) x).2 = madePairF p u x.2 :=
  ⟨rfl, rfl, rfl⟩

/-- 7. The making of the pair's mark leaves the joint at one pair of places, both at the place made. So ticks of
both ways after it give the sum, over every run of hops of both ways, of what the run carries, held at the pair of
places it reaches: each way's place moved by its own hops alone. -/
theorem after_the_pairs_making_ticks_of_both_ways_give_the_sum_over_runs_each_way_moved_by_its_own_hops
    (p : V3) (u : Bool) (Ψ : JField) (ts : List (Bool × Fin 3)) :
    jointTicks ts (madePairF p u Ψ) = ((jointRunsAlong ts).map (fun r =>
      onlyAtJ (reach (hopsOf true r) p) (reach (hopsOf false r) p) (jointCarried r (gainPair u (Ψ p p))))).sum := by
  rw [the_joint_field_after_ticks_is_the_sum_over_runs_of_both_ways]
  congr 1
  apply List.map_congr_left
  intro r _
  show jointRunField r (onlyAtJ p p (gainPair u (Ψ p p))) = _
  rw [a_joint_run_carries_a_joint_at_one_pair_of_places_to_the_pair_it_reaches, each_ways_place_is_moved_by_its_own_hops]

end APFSib.MobiusOccupant.JointRuns
