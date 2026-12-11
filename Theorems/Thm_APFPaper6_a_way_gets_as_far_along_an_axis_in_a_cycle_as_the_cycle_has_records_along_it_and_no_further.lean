/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_a_way_gets_as_far_along_an_axis_in_a_cycle_as_the_cycle_has_records_along_it_and_no_further
title: A way gets no further along an axis, either way, than the number of its records along that axis; the way with every sign plus gets exactly that far; so if the farthest a way gets is the same along each axis, each axis has the same number of records; and the cycle of five records gets half as far along its middle axis
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-20 17:01 HST, to this seat's question "Does a wave move at the same rate
 along each of the three axes?": "yes". A ruling, recorded in
 RULING_a_wave_moves_at_the_same_rate_along_each_of_the_three_axes_2026-11-20.
 Def_APFPaper6_HowFarAWayGetsAlongAnAxis (this pass), SUPPLIED. Pass 128, where the link between the
 rate of a wave along an axis and the records along it is by hand and by machine.
consumes_inputs: none.
statement: for an axis and a list of records, each an axis and a sign.
 (a_way_gets_no_further_along_an_axis_than_its_records_along_that_axis) how far the way gets along
 the axis is at most the number of records along it, and at least minus that number.
 (the_way_with_every_sign_plus_gets_as_far_as_its_records_along_the_axis) with every sign plus the
 way gets exactly as far as the number of records along the axis.
 (if_the_farthest_a_way_gets_is_the_same_along_each_axis_each_axis_has_the_same_number_of_records)
 for a list of axes: if the ways with every sign plus get equally far along the three axes, the
 three axes have the same number of records.
 (the_cycle_of_five_records_gets_half_as_far_along_its_middle_axis) for first, second, third,
 second, first: two records along the first axis, two along the second, one along the third.
 (there_and_back_has_two_records_along_each_axis) for first, second, third, third, second, first.
reading: this is the typed part of "each axis equally often is one rate along each axis". It is
 said of the farthest a way gets in a cycle, which is a count of hops. That a wave along an axis
 moves at that same rate is by hand and by machine (pass 128): no wave of a set length is in Lean.
not_claimed: that the author's ruling is of the farthest a way gets: it is of a wave, and the link
 is by hand. That a cycle is the shortest one. Which axis is the middle one. That the rule on file
 is the ledger's rule. A chance. Born.
-/
import Definitions.Def_APFPaper6_HowFarAWayGetsAlongAnAxis

set_option autoImplicit false
namespace APFPaper6.TurnRule3

theorem a_way_gets_no_further_along_an_axis_than_its_records_along_that_axis
    (a : Fin 3) (l : List (Fin 3 × Bool)) :
    reachAlong a l ≤ recordsAlong a l ∧ -(recordsAlong a l) ≤ reachAlong a l := by
  induction l with
  | nil => simp [reachAlong, recordsAlong]
  | cons r rs ih =>
    simp only [reachAlong, recordsAlong]
    split_ifs <;> omega

theorem the_way_with_every_sign_plus_gets_as_far_as_its_records_along_the_axis
    (a : Fin 3) (l : List (Fin 3)) :
    reachAlong a (l.map fun b => (b, true)) = recordsAlong a (l.map fun b => (b, true)) := by
  induction l with
  | nil => simp [reachAlong, recordsAlong]
  | cons b bs ih =>
    simp only [List.map_cons, reachAlong, recordsAlong, ih]
    split_ifs <;> simp

theorem if_the_farthest_a_way_gets_is_the_same_along_each_axis_each_axis_has_the_same_number_of_records
    (l : List (Fin 3))
    (h01 : reachAlong 0 (l.map fun b => (b, true)) = reachAlong 1 (l.map fun b => (b, true)))
    (h12 : reachAlong 1 (l.map fun b => (b, true)) = reachAlong 2 (l.map fun b => (b, true))) :
    recordsAlong 0 (l.map fun b => (b, true)) = recordsAlong 1 (l.map fun b => (b, true)) ∧
      recordsAlong 1 (l.map fun b => (b, true)) = recordsAlong 2 (l.map fun b => (b, true)) := by
  rw [← the_way_with_every_sign_plus_gets_as_far_as_its_records_along_the_axis 0 l,
    ← the_way_with_every_sign_plus_gets_as_far_as_its_records_along_the_axis 1 l,
    ← the_way_with_every_sign_plus_gets_as_far_as_its_records_along_the_axis 2 l]
  exact ⟨h01, h12⟩

theorem the_cycle_of_five_records_gets_half_as_far_along_its_middle_axis :
    recordsAlong 0 [(0, true), (1, true), (2, true), (1, true), (0, true)] = 2 ∧
      recordsAlong 1 [(0, true), (1, true), (2, true), (1, true), (0, true)] = 2 ∧
      recordsAlong 2 [(0, true), (1, true), (2, true), (1, true), (0, true)] = 1 := by
  decide +kernel

theorem there_and_back_has_two_records_along_each_axis :
    recordsAlong 0 [(0, true), (1, true), (2, true), (2, true), (1, true), (0, true)] = 2 ∧
      recordsAlong 1 [(0, true), (1, true), (2, true), (2, true), (1, true), (0, true)] = 2 ∧
      recordsAlong 2 [(0, true), (1, true), (2, true), (2, true), (1, true), (0, true)] = 2 := by
  decide +kernel

end APFPaper6.TurnRule3
