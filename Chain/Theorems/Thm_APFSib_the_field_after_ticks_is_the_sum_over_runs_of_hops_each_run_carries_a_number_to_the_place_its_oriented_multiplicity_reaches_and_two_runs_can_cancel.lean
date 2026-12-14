/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-13; research for the tree under record 196)
name: APFSib_the_field_after_ticks_is_the_sum_over_runs_of_hops_each_run_carries_a_number_to_the_place_its_oriented_multiplicity_reaches_and_two_runs_can_cancel
title: The field after ticks is the sum over runs of hops; each run carries a number to the place its oriented
 multiplicity reaches; and two runs can cancel
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 19:35: "Proceed as advised on the open items above" (this seat's next step:
 the field after ticks as a sum over runs). Used: the grid world (APFPaper6.MarkGrid: tickField, ahead, behind,
 onlyAt, act, Fr.mk); the relay and the side kept (APFPaper6.MarkWorld); oriented multiplicity (APFOriented.omult);
 this packet's twenty-seventh file (the relay adds, a tick of a field adds, keeping a side adds) and its
 twenty-eighth definition file. Basis line: built against master 76b2c9b, BASIS 58; bears on G′'s correspondence,
 record 108, record 156's exit (ii) and call 7 at the grid; no counted end imports it.
status: PROVED for the definitions supplied. Nothing here is an input.
statement: in words.
 1. (a_tick_is_the_sum_of_its_two_hops) A tick is the sum of its two hops, one with the axis and one against it.
 2. (a_hop_adds, a_run_of_hops_adds, ticks_add) A hop, a run of hops, and ticks along axes add.
 3. (the_field_after_ticks_is_the_sum_over_runs) So the field after ticks along a list of axes is the sum, over every
    run of hops along them, of that run's field.
 4. (behind_is_ahead_undone, nothing_stays_nothing, a_hop_carries_a_number_at_one_place_to_one_place,
    a_run_of_hops_carries_a_number_at_one_place_to_the_place_it_reaches) A run of hops carries a number held at one
    place to the one place it reaches.
 5. (from_one_place_the_field_after_ticks_is_the_sum_over_runs_of_what_each_carries_where_it_reaches) So from a
    number held at one place, the field after ticks is the sum, over every run, of what the run carries, held at the
    place it reaches.
 6. (the_place_a_run_of_hops_reaches,
    two_runs_of_hops_reach_one_place_exactly_when_their_drawings_have_one_oriented_multiplicity,
    a_run_of_hops_comes_back_exactly_when_its_drawing_has_oriented_multiplicity_nothing) The place a run reaches is
    the start moved, along each axis, by the oriented multiplicity of its drawing under the reverse hop. Two runs
    reach one place exactly when their drawings have one oriented multiplicity; a run comes back exactly when its
    drawing's is nothing.
 7. (two_runs_to_one_place_can_cancel) Along one axis three times from the number 1 at a place, the runs
    with-against-against and against-with-against reach one place and carry opposite numbers there.
 8. (after_a_making_ticks_give_the_sum_over_runs_from_the_place_made) A making leaves the field at one place, so
    ticks after a making give the sum over runs from the place made.
note: What it shows. On the grid world, a way's field after ticks is a family read off the world's own runs: each
 run of hops carries what it carries to one place, and the field holds only the sum at each place (3, 5). After a
 making the source is the world's own fragment, not a supplied list (8). The place a run reaches is its drawing's
 oriented multiplicity (6): G′'s correspondence of places with oriented multiplicities, said of the field's runs,
 with record 108's form. Two different runs of one oriented multiplicity reach one place, and they can cancel there
 (7): the field cannot hold which run came. Not by this file: the tied grid's joint field as runs of both ways (its
 ticks are each way's tick, as typed in the master); that the world's B01 places are these places; any reading of a
 field's number as a probability. It bears on record 156's exit (ii), whose reading is the author's. No lane. No
 claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim
 that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_AHopOfAWaysFieldARunOfHopsItsFieldWhereItReachesWhatItCarriesItsDrawingAndTicksAlongAListOfAxes
import Theorems.Thm_APFSib_G_prime_the_tied_grids_field_holds_a_family_of_fields_only_by_its_sum_every_fragment_acts_on_each_member_alike_and_a_makings_guard_reads_the_sum

set_option autoImplicit false

namespace APFSib.MobiusOccupant.SumOverRuns

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.MobiusOccupant.TheFieldKeepsTheSum

/-- 1. A tick is the sum of its two hops. -/
theorem a_tick_is_the_sum_of_its_two_hops (k : Fin 3) (ψ : V3 → Num4) :
    tickField k ψ = hop k true ψ + hop k false ψ := by
  funext p
  apply Num4.ext <;> simp [tickField, hop, Pi.add_apply, sum_r, sum_x, sum_y, sum_z, APFPaper6.MarkWorld.partOn]

/-- 2. A hop adds. -/
theorem a_hop_adds (k : Fin 3) (s : Bool) (ψ φ : V3 → Num4) : hop k s (ψ + φ) = hop k s ψ + hop k s φ := by
  funext p
  simp only [hop, Pi.add_apply, the_relay_adds, keeping_a_side_adds]

/-- 2. A run of hops adds. -/
theorem a_run_of_hops_adds (r : List (Fin 3 × Bool)) (ψ φ : V3 → Num4) :
    runField r (ψ + φ) = runField r ψ + runField r φ := by
  induction r generalizing ψ φ with
  | nil => rfl
  | cons h r ih => simp only [runField]; rw [a_hop_adds, ih]

/-- 2. Ticks along axes add. -/
theorem ticks_add (ks : List (Fin 3)) (ψ φ : V3 → Num4) : ticks ks (ψ + φ) = ticks ks ψ + ticks ks φ := by
  induction ks generalizing ψ φ with
  | nil => rfl
  | cons k ks ih => simp only [ticks]; rw [a_tick_of_a_field_adds, ih]

/-- 3. The field after ticks along a list of axes is the sum, over every run of hops along them, of that run's
field. -/
theorem the_field_after_ticks_is_the_sum_over_runs (ks : List (Fin 3)) (ψ : V3 → Num4) :
    ticks ks ψ = ((runsAlong ks).map (fun r => runField r ψ)).sum := by
  induction ks generalizing ψ with
  | nil => simp [ticks, runsAlong, runField]
  | cons k ks ih =>
    simp only [ticks, runsAlong, List.map_append, List.map_map, List.sum_append]
    rw [a_tick_is_the_sum_of_its_two_hops, ticks_add, ih, ih]
    rfl

/-- 4. One place behind another along an axis exactly when the other is one place ahead of it. -/
theorem behind_is_ahead_undone (k : Fin 3) (p c : V3) : (behind k p = c ↔ p = ahead k c) ∧ (ahead k p = c ↔ p = behind k c) := by
  fin_cases k <;> constructor <;> constructor <;> intro h <;> subst h <;> simp [behind, ahead]

/-- 4. A number at no place is nothing after a relay and a side kept. -/
theorem nothing_stays_nothing (s : Bool) :
    APFPaper6.MarkWorld.partOn s (APFPaper6.MarkWorld.relay ⟨0, 0, 0, 0⟩) = ⟨0, 0, 0, 0⟩ := by
  cases s <;> rfl

/-- 4. A hop carries a number held at one place to one place. -/
theorem a_hop_carries_a_number_at_one_place_to_one_place (k : Fin 3) (s : Bool) (c : V3) (q : Num4) :
    hop k s (onlyAt c q) = onlyAt (if s then ahead k c else behind k c)
      (APFPaper6.MarkWorld.partOn s (APFPaper6.MarkWorld.relay q)) := by
  funext p
  cases s
  · simp only [hop, onlyAt, Bool.false_eq_true, if_false]
    by_cases h : p = behind k c
    · rw [if_pos ((behind_is_ahead_undone k p c).2.2 h), if_pos h]
    · rw [if_neg (fun e => h ((behind_is_ahead_undone k p c).2.1 e)), if_neg h, nothing_stays_nothing]
  · simp only [hop, onlyAt, if_true]
    by_cases h : p = ahead k c
    · rw [if_pos ((behind_is_ahead_undone k p c).1.2 h), if_pos h]
    · rw [if_neg (fun e => h ((behind_is_ahead_undone k p c).1.1 e)), if_neg h, nothing_stays_nothing]

/-- 4. A run of hops carries a number held at one place to the one place it reaches. -/
theorem a_run_of_hops_carries_a_number_at_one_place_to_the_place_it_reaches (r : List (Fin 3 × Bool)) (c : V3)
    (q : Num4) : runField r (onlyAt c q) = onlyAt (reach r c) (carried r q) := by
  induction r generalizing c q with
  | nil => rfl
  | cons h r ih =>
    simp only [runField, reach, carried]
    rw [a_hop_carries_a_number_at_one_place_to_one_place, ih]

/-- 5. So the field after ticks from a number held at one place is the sum, over every run of hops, of what the
run carries, held at the place it reaches. -/
theorem from_one_place_the_field_after_ticks_is_the_sum_over_runs_of_what_each_carries_where_it_reaches
    (ks : List (Fin 3)) (c : V3) (q : Num4) :
    ticks ks (onlyAt c q) = ((runsAlong ks).map (fun r => onlyAt (reach r c) (carried r q))).sum := by
  rw [the_field_after_ticks_is_the_sum_over_runs]
  congr 1
  apply List.map_congr_left
  intro r _
  exact a_run_of_hops_carries_a_number_at_one_place_to_the_place_it_reaches r c q

/-- 6. The place a run of hops reaches is the start moved, along each axis, by how often the run hops with the
axis less how often against it: the oriented multiplicity of its drawing under the reverse hop. -/
theorem the_place_a_run_of_hops_reaches (r : List (Fin 3 × Bool)) (c : V3) :
    reach r c = ⟨c.x + APFOriented.omult revHop (hopDrawing r) (0, true),
      c.y + APFOriented.omult revHop (hopDrawing r) (1, true),
      c.z + APFOriented.omult revHop (hopDrawing r) (2, true)⟩ := by
  induction r generalizing c with
  | nil => simp [reach, APFOriented.omult, hopDrawing]
  | cons h r ih =>
    obtain ⟨k, s⟩ := h
    simp only [reach]
    rw [ih]
    fin_cases k <;> cases s <;>
      simp [ahead, behind, APFOriented.omult, hopDrawing, revHop] <;> ring_nf

/-- 6. So two runs of hops from one place reach one place exactly when their drawings have one oriented
multiplicity under the reverse hop. -/
theorem two_runs_of_hops_reach_one_place_exactly_when_their_drawings_have_one_oriented_multiplicity
    (r r' : List (Fin 3 × Bool)) (c : V3) :
    reach r c = reach r' c ↔ APFOriented.omult revHop (hopDrawing r) = APFOriented.omult revHop (hopDrawing r') := by
  rw [the_place_a_run_of_hops_reaches, the_place_a_run_of_hops_reaches]
  constructor
  · intro e
    simp only [V3.mk.injEq, add_right_inj] at e
    obtain ⟨ex, ey, ez⟩ := e
    have neg : ∀ u : List (Fin 3 × Bool), ∀ k : Fin 3,
        APFOriented.omult revHop (hopDrawing u) (k, false) = -APFOriented.omult revHop (hopDrawing u) (k, true) := by
      intro u k
      simp [APFOriented.omult, revHop]
    have hk : ∀ k : Fin 3, APFOriented.omult revHop (hopDrawing r) (k, true) =
        APFOriented.omult revHop (hopDrawing r') (k, true) := by
      intro k
      fin_cases k
      exacts [ex, ey, ez]
    funext h
    obtain ⟨k, s⟩ := h
    cases s
    · rw [neg, neg, hk]
    · exact hk k
  · intro e
    rw [e]

/-- 6. So a run of hops comes back to its start exactly when its drawing's oriented multiplicity is nothing
(record 108's form, for the field's runs). -/
theorem a_run_of_hops_comes_back_exactly_when_its_drawing_has_oriented_multiplicity_nothing
    (r : List (Fin 3 × Bool)) (c : V3) :
    reach r c = c ↔ APFOriented.omult revHop (hopDrawing r) = 0 := by
  have h := two_runs_of_hops_reach_one_place_exactly_when_their_drawings_have_one_oriented_multiplicity r [] c
  have e0 : APFOriented.omult revHop (hopDrawing []) = 0 := by
    funext x
    simp [APFOriented.omult, hopDrawing]
  rw [e0] at h
  exact h

/-- 7. Two different runs of hops along one axis three times, from a number held at one place, reach one place
and carry opposite numbers there: each alone leaves something, and the field, which holds their sum, holds
nothing of the two. -/
theorem two_runs_to_one_place_can_cancel (c : V3) :
    [((0 : Fin 3), true), (0, false), (0, false)] ∈ runsAlong [0, 0, 0] ∧
      [((0 : Fin 3), false), (0, true), (0, false)] ∈ runsAlong [0, 0, 0] ∧
      [((0 : Fin 3), true), (0, false), (0, false)] ≠ [((0 : Fin 3), false), (0, true), (0, false)] ∧
      reach [((0 : Fin 3), true), (0, false), (0, false)] c = reach [((0 : Fin 3), false), (0, true), (0, false)] c ∧
      carried [((0 : Fin 3), true), (0, false), (0, false)] ⟨1, 0, 0, 0⟩ = ⟨0, 0, 0, -1⟩ ∧
      carried [((0 : Fin 3), false), (0, true), (0, false)] ⟨1, 0, 0, 0⟩ = ⟨0, 0, 0, 1⟩ ∧
      (⟨0, 0, 0, -1⟩ : Num4) + ⟨0, 0, 0, 1⟩ = 0 := by
  refine ⟨by decide, by decide, by decide, ?_, rfl, rfl, rfl⟩
  apply (two_runs_of_hops_reach_one_place_exactly_when_their_drawings_have_one_oriented_multiplicity _ _ c).2
  funext h
  simp [APFOriented.omult, hopDrawing, List.count_cons]
  omega

/-- 8. A making leaves a way's field at one place; so ticks after a making give the sum, over every run of hops, of
what the run carries of the number made, held at the place it reaches. The family is read off the world's own
runs. -/
theorem after_a_making_ticks_give_the_sum_over_runs_from_the_place_made (p : V3) (k : Fin 3) (s : Bool)
    (x : APFPaper6.MarkGrid.St) (ks : List (Fin 3)) :
    ticks ks (APFPaper6.MarkGrid.act (APFPaper6.MarkGrid.Fr.mk p k s) x).2 =
      ((runsAlong ks).map (fun r => onlyAt (reach r p) (carried r (APFPaper6.MarkWorld.partOn s (x.2 p))))).sum :=
  from_one_place_the_field_after_ticks_is_the_sum_over_runs_of_what_each_carries_where_it_reaches ks p _

end APFSib.MobiusOccupant.SumOverRuns
