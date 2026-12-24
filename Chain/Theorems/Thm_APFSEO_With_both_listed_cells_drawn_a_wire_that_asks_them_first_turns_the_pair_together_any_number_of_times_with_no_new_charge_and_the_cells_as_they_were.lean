/-
name: APFSEO_With_both_listed_cells_drawn_a_wire_that_asks_them_first_turns_the_pair_together_any_number_of_times_with_no_new_charge_and_the_cells_as_they_were
title: With both listed cells drawn, a wire that asks them first turns the pair together any number of times with no new charge and the cells as they were
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What can stay true while the rings keep turning?" (Closet apf-seo/mobius-reentry-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. listed_fixed, gate_values, gate_side, no_charge: the guarded wire.
 2. joint_tracks, same_list, same_lit, iterates, path_run, path_empty: repeated.
 3. paid_probe_free_suffix: after one paid reading the turns add nothing to the bill.
note: It uses that the original charge is of what a wire can change on some memory. On the original two-ring form as wires and readings. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_AWireThatActsOnlyWhenBothListedCellsAreDrawn
import Theorems.Thm_APFSEO_After_a_drive_has_been_read_the_pair_can_turn_together_any_number_of_times_at_two_units_in_all_and_no_word_does_even_one_such_turn_from_clear_places_for_less
import Theorems.Thm_APFSEO_A_yes_or_no_question_of_two_rings_is_kept_by_every_common_turn_exactly_when_it_asks_of_their_relative_phase_and_the_half_and_half_stages_are_those_where_the_drives_differ
import Definitions.Def_APFSEO_AnyNumberOfCommonTurnsAsOneWord

set_option autoImplicit false

namespace ReentryStudy

open APFPaper1.Continuation APFMark.Inside LawsOfForm

open APFBuilder.OccupantRebuilt APFSib.HeldRingWorld

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1Finish

open APFPaper1.RecordOccupant APFB06.ByTheTie

open RingExperiment RawRotation WireCheck

theorem listed_fixed (v : Wire2) (z : Mem) : (runWire G.dims (gate v) z).1 = z.1 := by
  funext i
  fin_cases i <;> rfl

theorem gate_values (v : Wire2) (z : Mem) (j : Fin (G.dims.2 + 1)) :
    value ((runWire G.dims (gate v) z).2 j) =
    if lit z then value ((runWire G.dims v z).2 j) else value (z.2 j) := by
  change see z (branch (.var 0) fun a => branch (.var 1) fun b =>
    if a && b then v.2 j else .var (2+j.val)) = _
  rw [mux,mux]
  change see z (if lit z then v.2 j else .var (2+j.val)) = _
  cases lit z
  · fin_cases j <;> rfl
  · rfl

theorem gate_side (v : Wire2) (z : Mem) (i : Fin 2) :
    sideAt G.dims G.content i (runWire G.dims (gate v) z) = sideAt G.dims G.content i z := by
  have a (u : Mem) : sideAt G.dims G.content i u =
      (value (u.1 i) || !value (u.2 (if i = 0 then 0 else 9))) := by
    fin_cases i <;> rfl
  rw [a,a z,listed_fixed,gate_values]
  cases e : lit z with
  | false => rfl
  | true =>
    unfold lit at e
    obtain ⟨l,r⟩ := Bool.and_eq_true _ _ |>.mp e
    have h : value (z.1 i) = true := by
      fin_cases i
      · exact l
      · exact r
    rw [h]
    rfl

theorem no_charge (v : Wire2) :
    APFMark.Words.keptFrag G G G (.wire G (gate v)) = ∅ := by
  ext i
  rw [APFMark.Words.what_a_wire_keeps]
  constructor
  · rintro ⟨z,h⟩
    exact (h (gate_side v z i)).elim
  · intro h
    exact (Finset.notMem_empty _ h).elim

theorem joint_tracks (z : Mem) (o : PairState) (t : tracks z o) (h : lit z = true) :
    tracks (nextState z) (advance o) := by
  have a : tracks (runWire G.dims bothWire z) (advance o) := by
    rw [bothWire,APFMark.Wired.one_wire_after_another_is_a_wire]
    exact moved_tracks z o t
  apply inside _ _ _ a
  intro j
  rw [nextState,gate_values,h]
  rfl

theorem same_list (z : Mem) (n : ℕ) : (nextState^[n] z).1 = z.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',nextState,listed_fixed]
    exact ih

theorem same_lit (z : Mem) (n : ℕ) : lit (nextState^[n] z) = lit z := by
  unfold lit
  rw [same_list]

theorem iterates (z : Mem) (o : PairState) (t : tracks z o) (h : lit z = true) (n : ℕ) :
    tracks (nextState^[n] z) (advance^[n] o) := by
  induction n with
  | zero => exact t
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact joint_tracks _ _ ih ((same_lit z n).trans h)

theorem path_run (z : Mem) (n : ℕ) :
    Executes APFMark.Words.step (path n) z (nextState^[n] z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ⟨_,⟨trivial,rfl⟩,ih (nextState z)⟩

theorem path_empty (n : ℕ) : charge (path n) = ∅ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change APFMark.Words.keptFrag G G G (.wire G (gate bothWire)) ∪ charge (path n) = _
    rw [no_charge,ih,Finset.empty_union]

theorem paid_probe_free_suffix (z : Mem) (o : PairState) (t : tracks z o)
    (h : lit z = true) (p : value (z.2 0) = true) (n : ℕ) :
    Executes APFMark.Words.step (probe (path n)) z (nextState^[n] z) ∧
    WireCheck.follows z (probe (path n)) ∧ charge (probe (path n)) = {0} ∧
    tracks (nextState^[n] z) (advance^[n] o) ∧ (nextState^[n] z).1 = z.1 := by
  have e := (probe_run _ _ _).mpr ⟨p,path_run z n⟩
  refine ⟨e,(APFMark.Words.a_word_can_follow_exactly_when_it_runs _ _ _).mpr ⟨_,e⟩,
    ?_,iterates z o t h n,same_list z n⟩
  rw [probe_union,path_empty,Finset.union_empty]

end ReentryStudy
