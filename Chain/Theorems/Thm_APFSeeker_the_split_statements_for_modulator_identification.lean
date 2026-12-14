/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 150
name: APFSeeker_the_split_statements_for_modulator_identification
title: Split in the modulator identification
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 150, Split150.lean and its original source and build records.
statement: Establishes split results for modulator identification, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheSplitForModulatorIdentification

set_option autoImplicit false

open LawsOfForm APFPaper1.Continuation APFOne

open APFMark.Inside (Wire twoModulators modulator runWire feedBack firstRingWire secondRingWire
  firstCellIn secondCellIn firstOf secondOf readsCell ringWireIn cellIn)

open APFMark.Wired

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room)

open Seeker.Domain089 (context89)

namespace Seeker.Split150

theorem preRuns (k : Fin 2) (s : Room) : Executes step (pre k) s (mid k s) :=
  ⟨_, ⟨trivial,rfl⟩, _, ⟨trivial,rfl⟩, _, ⟨trivial,rfl⟩, rfl⟩

theorem endpoint (k : Fin 2) (s : Room) :
    act (tick k) (act (tick k) (mid k s)) = Knock132.after k s := by
  fin_cases k <;> rfl

theorem tailRuns (k : Fin 2) (s : Room) : Executes step (tail k) (mid k s) (Knock132.after k s) := by
  rw [← endpoint]
  exact ⟨_, ⟨trivial,rfl⟩, _, ⟨trivial,rfl⟩, rfl⟩

theorem splitRuns (k : Fin 2) (s : Room) : Executes step (split k) s (Knock132.after k s) :=
  (executes_append step _ _ _ _).2 ⟨_, preRuns k s, tailRuns k s⟩

theorem keptFeedback (k : Fin 2) : keptFrag gTwo gTwo gTwo (feedback k) = {inrE gTwo k} := by
  have h := APFMark.KeptOfTwo.each_feed_back_keeps_exactly_its_own_places_record
  change (APFMark.Words.keptFrag twoModulators twoModulators twoModulators
    (.wire twoModulators (feedbackWire k))).map (inrE gTwo) = _
  fin_cases k
  · change (APFMark.Words.keptFrag _ _ _ (.wire _ (feedBack _ 0 0))).map _ = _
    rw [h.1, Finset.map_singleton]
    rfl
  · change (APFMark.Words.keptFrag _ _ _ (.wire _ (feedBack _ 1 9))).map _ = _
    rw [h.2, Finset.map_singleton]
    rfl

theorem keptTick (k : Fin 2) : keptFrag gTwo gTwo gTwo (tick k) = ∅ := by
  have empty : APFMark.Words.keptFrag twoModulators twoModulators twoModulators
      (.wire twoModulators (ringWire k)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨z, hz⟩ := (APFMark.Words.what_a_wire_keeps _ _ _).1 hi
    fin_cases k <;> fin_cases i <;> exact hz rfl
  change (APFMark.Words.keptFrag _ _ _ (.wire _ (ringWire k))).map (inrE gTwo) = _
  rw [empty, Finset.map_empty]

theorem preCharge (k : Fin 2) : charge (pre k) = {inrE gTwo k} := by
  change keptFrag _ _ _ (feedback k) ∪ (keptFrag _ _ _ (tick k) ∪
    (keptFrag _ _ _ (tick k) ∪ ∅)) = _
  simp only [keptFeedback, keptTick, Finset.union_empty]

theorem tailCharge (k : Fin 2) : charge (tail k) = ∅ := by
  change keptFrag _ _ _ (tick k) ∪ (keptFrag _ _ _ (tick k) ∪ ∅) = _
  simp only [keptTick, Finset.union_empty]

theorem splitCharge (k : Fin 2) : charge (split k) = charge (Knock132.nativeWord k) := by
  rw [split, charge_append, preCharge, tailCharge, Finset.union_empty, Knock132.nativeCharge]

private theorem oneFeedback (z : APFMark.Inside.St modulator) :
    readsCell (runWire modulator.dims (feedBack modulator 0 0) z) =
      (!(readsCell z).1, (readsCell z).2) :=
  Prod.ext (APFMark.Inside.the_feed_back_of_a_mark_turns_the_cell_inside_it_over modulator 0 0
    APFMark.Inside.the_modulators_place_has_a_mark_with_its_cell_inside z)
    (funext fun j => congrArg value
      (APFMark.Inside.the_feed_back_leaves_every_other_cell_off_the_list_as_drawn modulator
        0 0 z j.succ (Fin.succ_ne_zero j)))

private theorem oneTick (z : APFMark.Inside.St modulator) :
    readsCell (runWire modulator.dims (ringWireIn cellIn) z) =
      ((readsCell z).1, eightStep (readsCell z).1 (readsCell z).2) :=
  Prod.ext rfl (APFMark.Inside.one_step_of_the_ring_wire_reads_as_the_archives_ring_step cellIn z)

theorem feedbackReading (k : Fin 2) (s : Room) :
    context89 (act (feedback k) s).2 k = (!(context89 s.2 k).1, (context89 s.2 k).2) := by
  fin_cases k
  · exact (congrArg readsCell (the_first_feed_back_runs_the_first_part_and_leaves_the_second s.2).1).trans
      (oneFeedback (firstOf s.2))
  · exact (congrArg readsCell (the_second_feed_back_runs_the_second_part_and_leaves_the_first s.2).1).trans
      (oneFeedback (secondOf s.2))

theorem tickReading (k : Fin 2) (s : Room) :
    context89 (act (tick k) s).2 k = ((context89 s.2 k).1,
      eightStep (context89 s.2 k).1 (context89 s.2 k).2) := by
  fin_cases k
  · exact (congrArg readsCell (a_step_of_the_first_ring_runs_the_first_part_and_leaves_the_second s.2).1).trans
      (oneTick (firstOf s.2))
  · exact (congrArg readsCell (a_step_of_the_second_ring_runs_the_second_part_and_leaves_the_first s.2).1).trans
      (oneTick (secondOf s.2))

theorem midReading (k : Fin 2) (s : Room) :
    context89 (mid k s).2 k = (!(context89 s.2 k).1,
      settle eightStep (!(context89 s.2 k).1) 2 (context89 s.2 k).2) := by
  simp only [mid, tickReading, feedbackReading]
  rfl

end Seeker.Split150
