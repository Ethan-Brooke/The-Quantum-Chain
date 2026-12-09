/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-28; not gated, not reviewed)
name: APFSib_in_the_context_of_two_modulators_each_ring_that_erases_nothing_runs_its_own_part_so_each_knock_and_the_two_together_erase_nothing_and_keep_the_sides_and_the_quarter_turn
title: Part (C) carried to the world of record's context of two modulators. Each place's ring that erases nothing runs that place's part as the modulator's ring that erases nothing runs its context, and leaves the other part. Two states have one profile exactly when each part does. So each place's knock with its ring, and the two together, erase nothing; each ring keeps no record; each knock leaves its place's side as the knock of record does and the other place's side as it is; and where a part's ring is settled its knock is the carrier's quarter turn there, while a part that is not settled is never settled
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 08:38 Pacific: "That's better keep pushing". This seat's part (C)
 file in the modulator's context. The builder's pass 210 (each place's part runs as the one-modulator context:
 firstOf, secondOf, the feed-backs and the knocks of record) and pass 272 (the side of each place is the side of
 its part). The world of marks in word form (what a wire keeps, what can follow).
status: Theorems about the SUPPLIED context of two modulators with this seat's SUPPLIED rings
 (Def_APFSib_TwoRingsThatEraseNothingInTheContextOfTwoModulatorsAndTheirKnocks). No declared input is used.
statement: in words.
 1. Each place's ring that erases nothing runs that place's part as the modulator's ring that erases nothing,
    and leaves the other part. So each place's knock with it runs its part as the modulator's knock with it.
 2. Two states of the context of two have one profile exactly when the first parts have one profile and the
    second parts have one profile.
 3. Each ring changes the side of neither place, so it keeps no record; and it erases nothing.
 4. Each knock erases nothing, and so do the two knocks together, the marks half of a coupled step with these
    rings.
 5. Each knock leaves its own place's side as the knock of record at that place does, and the other place's side
    as it is.
 6. Where a part's ring is settled, that place's knock is the carrier's quarter turn on that part's two outputs.
    Where it is not settled, no number of that place's knocks settles it.
 7. The theorem of the file joins 3 to 6.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged. This rules nothing. Row 85 is
 built with the rings of record; with these rings its parts 1 and 41 would have to be built again, and that is not
 done here.
-/
import Definitions.Def_APFSib_TwoRingsThatEraseNothingInTheContextOfTwoModulatorsAndTheirKnocks
import Theorems.Thm_APFSib_a_ring_of_the_modulator_that_erases_nothing_its_knock_turns_the_places_side_erases_nothing_and_is_the_quarter_turn_where_the_ring_is_settled_but_it_never_settles
import Theorems.Thm_APFMark_in_the_context_of_two_each_places_feed_back_and_knock_keep_exactly_that_places_record_so_the_coupled_step_keeps_exactly_the_two_marks_records_and_none_of_the_grid

set_option autoImplicit false
open LawsOfForm APFMark.Inside APFSib.ReversibleRing

namespace APFSib.ReversibleRingTwo

/-- 1. The first place's ring runs the first part and leaves the second. -/
theorem the_first_ring_runs_the_first_part_and_leaves_the_second (z : St twoModulators) :
    firstOf (runWire twoModulators.dims firstRevRingWire z) = runWire modulator.dims revRingWire (firstOf z) ∧
      secondOf (runWire twoModulators.dims firstRevRingWire z) = secondOf z :=
  ⟨Prod.ext (funext fun i => by fin_cases i; rfl) (funext fun m => by fin_cases m <;> rfl),
    Prod.ext (funext fun i => by fin_cases i; rfl) (funext fun m => by fin_cases m <;> rfl)⟩

/-- 1. The second place's ring runs the second part and leaves the first. -/
theorem the_second_ring_runs_the_second_part_and_leaves_the_first (z : St twoModulators) :
    secondOf (runWire twoModulators.dims secondRevRingWire z) = runWire modulator.dims revRingWire (secondOf z) ∧
      firstOf (runWire twoModulators.dims secondRevRingWire z) = firstOf z :=
  ⟨Prod.ext (funext fun i => by fin_cases i; rfl) (funext fun m => by fin_cases m <;> rfl),
    Prod.ext (funext fun i => by fin_cases i; rfl) (funext fun m => by fin_cases m <;> rfl)⟩

/-- 2. Two states of the context of two have one profile exactly when each part does. -/
theorem two_states_have_one_profile_exactly_when_each_part_does (x y : St twoModulators) :
    APFMark.Words.InClass twoModulators x = APFMark.Words.InClass twoModulators y ↔
      APFMark.Words.InClass modulator (firstOf x) = APFMark.Words.InClass modulator (firstOf y) ∧
        APFMark.Words.InClass modulator (secondOf x) = APFMark.Words.InClass modulator (secondOf y) := by
  simp only [APFMark.Words.two_states_have_the_same_profile_exactly_when_they_agree_in_value_at_every_cell]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun _ => h1 0, fun m => h2 _⟩, ⟨fun _ => h1 1, fun m => h2 _⟩⟩
  · rintro ⟨⟨f1, f2⟩, ⟨s1, s2⟩⟩
    refine ⟨fun i => ?_, fun j => ?_⟩
    · fin_cases i
      · exact f1 0
      · exact s1 0
    · by_cases hj : j.val < 9
      · have e := f2 ⟨j.val, hj⟩
        have ej : (⟨j.val, Nat.lt_of_lt_of_le hj (by decide)⟩ : Fin 18) = j := Fin.ext rfl
        simpa [firstOf, ej] using e
      · have hj18 : j.val < 18 := j.isLt
        have hm : j.val - 9 < 9 := by omega
        have e := s2 ⟨j.val - 9, hm⟩
        have ej : (⟨j.val - 9 + 9, Nat.add_lt_add_right hm 9⟩ : Fin 18) = j := Fin.ext (by simp; omega)
        simpa [secondOf, ej] using e

/-- 1. The first place's knock runs the first part as the modulator's knock with its ring, and leaves the
second. -/
theorem the_first_knock_runs_the_first_part_and_leaves_the_second (z : St twoModulators) :
    firstOf (revKnockFirst z) = revKnock (firstOf z) ∧ secondOf (revKnockFirst z) = secondOf z := by
  have hf := APFMark.Wired.the_first_feed_back_runs_the_first_part_and_leaves_the_second z
  have hr := the_first_ring_runs_the_first_part_and_leaves_the_second
    (runWire twoModulators.dims (feedBack twoModulators 0 0) z)
  refine ⟨?_, ?_⟩
  · show firstOf (runWire twoModulators.dims firstRevRingWire
      (runWire twoModulators.dims (feedBack twoModulators 0 0) z)) = _
    rw [hr.1, hf.1]
    rfl
  · show secondOf (runWire twoModulators.dims firstRevRingWire
      (runWire twoModulators.dims (feedBack twoModulators 0 0) z)) = _
    rw [hr.2, hf.2]

/-- 1. The second place's knock runs the second part, and leaves the first. -/
theorem the_second_knock_runs_the_second_part_and_leaves_the_first (z : St twoModulators) :
    secondOf (revKnockSecond z) = revKnock (secondOf z) ∧ firstOf (revKnockSecond z) = firstOf z := by
  have hf := APFMark.Wired.the_second_feed_back_runs_the_second_part_and_leaves_the_first z
  have hr := the_second_ring_runs_the_second_part_and_leaves_the_first
    (runWire twoModulators.dims (feedBack twoModulators 1 9) z)
  refine ⟨?_, ?_⟩
  · show secondOf (runWire twoModulators.dims secondRevRingWire
      (runWire twoModulators.dims (feedBack twoModulators 1 9) z)) = _
    rw [hr.1, hf.1]
    rfl
  · show firstOf (runWire twoModulators.dims secondRevRingWire
      (runWire twoModulators.dims (feedBack twoModulators 1 9) z)) = _
    rw [hr.2, hf.2]

/-- 3. Each ring changes the side of neither place. -/
theorem each_ring_changes_the_side_of_neither_place (z : St twoModulators) (i : Fin 2) :
    sideAt twoModulators.dims twoModulators.content i (runWire twoModulators.dims firstRevRingWire z) =
        sideAt twoModulators.dims twoModulators.content i z ∧
      sideAt twoModulators.dims twoModulators.content i (runWire twoModulators.dims secondRevRingWire z) =
        sideAt twoModulators.dims twoModulators.content i z := by
  have h1 := the_first_ring_runs_the_first_part_and_leaves_the_second z
  have h2 := the_second_ring_runs_the_second_part_and_leaves_the_first z
  fin_cases i
  · refine ⟨?_, ?_⟩
    · show sideAt twoModulators.dims twoModulators.content 0 _ = sideAt twoModulators.dims twoModulators.content 0 z
      rw [APFMark.KeptOfTwo.the_side_of_the_first_place_is_the_side_of_the_first_part,
        APFMark.KeptOfTwo.the_side_of_the_first_place_is_the_side_of_the_first_part, h1.1]
      exact APFSib.ReversibleRingThm.a_step_of_the_ring_changes_no_side (firstOf z)
    · show sideAt twoModulators.dims twoModulators.content 0 _ = sideAt twoModulators.dims twoModulators.content 0 z
      rw [APFMark.KeptOfTwo.the_side_of_the_first_place_is_the_side_of_the_first_part,
        APFMark.KeptOfTwo.the_side_of_the_first_place_is_the_side_of_the_first_part, h2.2]
  · refine ⟨?_, ?_⟩
    · show sideAt twoModulators.dims twoModulators.content 1 _ = sideAt twoModulators.dims twoModulators.content 1 z
      rw [APFMark.KeptOfTwo.the_side_of_the_second_place_is_the_side_of_the_second_part,
        APFMark.KeptOfTwo.the_side_of_the_second_place_is_the_side_of_the_second_part, h1.2]
    · show sideAt twoModulators.dims twoModulators.content 1 _ = sideAt twoModulators.dims twoModulators.content 1 z
      rw [APFMark.KeptOfTwo.the_side_of_the_second_place_is_the_side_of_the_second_part,
        APFMark.KeptOfTwo.the_side_of_the_second_place_is_the_side_of_the_second_part, h2.1]
      exact APFSib.ReversibleRingThm.a_step_of_the_ring_changes_no_side (secondOf z)

/-- 3. So each ring keeps no record. -/
theorem each_ring_keeps_no_record :
    APFMark.Words.keptFrag twoModulators twoModulators twoModulators
        (APFMark.Words.Fr.wire twoModulators firstRevRingWire) = ∅ ∧
      APFMark.Words.keptFrag twoModulators twoModulators twoModulators
        (APFMark.Words.Fr.wire twoModulators secondRevRingWire) = ∅ := by
  constructor
  · ext i
    simp only [Finset.notMem_empty, iff_false]
    intro hi
    obtain ⟨z, hz⟩ := (APFMark.Words.what_a_wire_keeps twoModulators firstRevRingWire i).mp hi
    exact hz (each_ring_changes_the_side_of_neither_place z i).1
  · ext i
    simp only [Finset.notMem_empty, iff_false]
    intro hi
    obtain ⟨z, hz⟩ := (APFMark.Words.what_a_wire_keeps twoModulators secondRevRingWire i).mp hi
    exact hz (each_ring_changes_the_side_of_neither_place z i).2

/-- 3. Each ring erases nothing. -/
theorem each_ring_erases_nothing (x y : St twoModulators) :
    (APFMark.Words.InClass twoModulators (runWire twoModulators.dims firstRevRingWire x) =
        APFMark.Words.InClass twoModulators (runWire twoModulators.dims firstRevRingWire y) →
      APFMark.Words.InClass twoModulators x = APFMark.Words.InClass twoModulators y) ∧
    (APFMark.Words.InClass twoModulators (runWire twoModulators.dims secondRevRingWire x) =
        APFMark.Words.InClass twoModulators (runWire twoModulators.dims secondRevRingWire y) →
      APFMark.Words.InClass twoModulators x = APFMark.Words.InClass twoModulators y) := by
  constructor
  · intro h
    rw [two_states_have_one_profile_exactly_when_each_part_does] at h ⊢
    rw [(the_first_ring_runs_the_first_part_and_leaves_the_second x).1,
      (the_first_ring_runs_the_first_part_and_leaves_the_second y).1,
      (the_first_ring_runs_the_first_part_and_leaves_the_second x).2,
      (the_first_ring_runs_the_first_part_and_leaves_the_second y).2] at h
    exact ⟨APFSib.ReversibleRingThm.a_step_of_the_ring_erases_nothing _ _ h.1, h.2⟩
  · intro h
    rw [two_states_have_one_profile_exactly_when_each_part_does] at h ⊢
    rw [(the_second_ring_runs_the_second_part_and_leaves_the_first x).1,
      (the_second_ring_runs_the_second_part_and_leaves_the_first y).1,
      (the_second_ring_runs_the_second_part_and_leaves_the_first x).2,
      (the_second_ring_runs_the_second_part_and_leaves_the_first y).2] at h
    exact ⟨h.1, APFSib.ReversibleRingThm.a_step_of_the_ring_erases_nothing _ _ h.2⟩

/-- 4. The first place's knock erases nothing. -/
theorem the_first_knock_erases_nothing (x y : St twoModulators)
    (h : APFMark.Words.InClass twoModulators (revKnockFirst x) =
      APFMark.Words.InClass twoModulators (revKnockFirst y)) :
    APFMark.Words.InClass twoModulators x = APFMark.Words.InClass twoModulators y := by
  rw [two_states_have_one_profile_exactly_when_each_part_does] at h ⊢
  rw [(the_first_knock_runs_the_first_part_and_leaves_the_second x).1,
    (the_first_knock_runs_the_first_part_and_leaves_the_second y).1,
    (the_first_knock_runs_the_first_part_and_leaves_the_second x).2,
    (the_first_knock_runs_the_first_part_and_leaves_the_second y).2] at h
  exact ⟨APFSib.ReversibleRingThm.the_knock_erases_nothing _ _ h.1, h.2⟩

/-- 4. The second place's knock erases nothing. -/
theorem the_second_knock_erases_nothing (x y : St twoModulators)
    (h : APFMark.Words.InClass twoModulators (revKnockSecond x) =
      APFMark.Words.InClass twoModulators (revKnockSecond y)) :
    APFMark.Words.InClass twoModulators x = APFMark.Words.InClass twoModulators y := by
  rw [two_states_have_one_profile_exactly_when_each_part_does] at h ⊢
  rw [(the_second_knock_runs_the_second_part_and_leaves_the_first x).1,
    (the_second_knock_runs_the_second_part_and_leaves_the_first y).1,
    (the_second_knock_runs_the_second_part_and_leaves_the_first x).2,
    (the_second_knock_runs_the_second_part_and_leaves_the_first y).2] at h
  exact ⟨h.1, APFSib.ReversibleRingThm.the_knock_erases_nothing _ _ h.2⟩

/-- 4. The two knocks together, the marks half of a coupled step with these rings, erase nothing. -/
theorem the_two_knocks_together_erase_nothing (x y : St twoModulators)
    (h : APFMark.Words.InClass twoModulators (revKnockFirst (revKnockSecond x)) =
      APFMark.Words.InClass twoModulators (revKnockFirst (revKnockSecond y))) :
    APFMark.Words.InClass twoModulators x = APFMark.Words.InClass twoModulators y :=
  the_second_knock_erases_nothing x y (the_first_knock_erases_nothing _ _ h)

/-- 5. The first place's knock leaves its side as the knock of record there does, and the second's as it is. -/
theorem the_first_knock_and_the_sides (z : St twoModulators) :
    sideAt twoModulators.dims twoModulators.content 0 (revKnockFirst z) =
        sideAt twoModulators.dims twoModulators.content 0 (knockFirst z) ∧
      sideAt twoModulators.dims twoModulators.content 1 (revKnockFirst z) =
        sideAt twoModulators.dims twoModulators.content 1 z := by
  refine ⟨?_, ?_⟩
  · rw [APFMark.KeptOfTwo.the_side_of_the_first_place_is_the_side_of_the_first_part,
      APFMark.KeptOfTwo.the_side_of_the_first_place_is_the_side_of_the_first_part,
      (the_first_knock_runs_the_first_part_and_leaves_the_second z).1,
      (APFMark.Wired.a_knock_of_the_first_place_is_a_knock_of_its_part_and_leaves_the_other_part z).1]
    exact APFSib.ReversibleRingThm.the_side_after_the_knock_is_the_side_after_the_archives_knock _
  · rw [APFMark.KeptOfTwo.the_side_of_the_second_place_is_the_side_of_the_second_part,
      APFMark.KeptOfTwo.the_side_of_the_second_place_is_the_side_of_the_second_part,
      (the_first_knock_runs_the_first_part_and_leaves_the_second z).2]

/-- 5. The second place's knock leaves its side as the knock of record there does, and the first's as it is. -/
theorem the_second_knock_and_the_sides (z : St twoModulators) :
    sideAt twoModulators.dims twoModulators.content 1 (revKnockSecond z) =
        sideAt twoModulators.dims twoModulators.content 1 (knockSecond z) ∧
      sideAt twoModulators.dims twoModulators.content 0 (revKnockSecond z) =
        sideAt twoModulators.dims twoModulators.content 0 z := by
  refine ⟨?_, ?_⟩
  · rw [APFMark.KeptOfTwo.the_side_of_the_second_place_is_the_side_of_the_second_part,
      APFMark.KeptOfTwo.the_side_of_the_second_place_is_the_side_of_the_second_part,
      (the_second_knock_runs_the_second_part_and_leaves_the_first z).1,
      (APFMark.Wired.a_knock_of_the_second_place_is_a_knock_of_its_part_and_leaves_the_other_part z).1]
    exact APFSib.ReversibleRingThm.the_side_after_the_knock_is_the_side_after_the_archives_knock _
  · rw [APFMark.KeptOfTwo.the_side_of_the_first_place_is_the_side_of_the_first_part,
      APFMark.KeptOfTwo.the_side_of_the_first_place_is_the_side_of_the_first_part,
      (the_second_knock_runs_the_second_part_and_leaves_the_first z).2]

/-- 6. Where the first part's ring is settled, the first knock is the carrier's quarter turn on it; where it is
not, no number of first knocks settles it. -/
theorem the_first_knock_on_a_settled_part_and_an_unsettled_one (z : St twoModulators) :
    (APFPaper5.K1.SideAndRing.held (readsCell (firstOf z)) →
      outputsAsCoords (firstOf (revKnockFirst z)) = APFPaper5.K3.coordQuarter (outputsAsCoords (firstOf z))) ∧
    (¬ APFPaper5.K1.SideAndRing.held (readsCell (firstOf z)) →
      ¬ APFPaper5.K1.SideAndRing.held (readsCell (firstOf (revKnockFirst z)))) := by
  rw [(the_first_knock_runs_the_first_part_and_leaves_the_second z).1]
  exact ⟨APFSib.ReversibleRingThm.where_the_ring_is_settled_the_knock_is_the_carriers_quarter_turn _,
    APFSib.ReversibleRingThm.where_the_ring_is_not_settled_the_knock_leaves_it_not_settled _⟩

/-- 6. The same for the second place. -/
theorem the_second_knock_on_a_settled_part_and_an_unsettled_one (z : St twoModulators) :
    (APFPaper5.K1.SideAndRing.held (readsCell (secondOf z)) →
      outputsAsCoords (secondOf (revKnockSecond z)) = APFPaper5.K3.coordQuarter (outputsAsCoords (secondOf z))) ∧
    (¬ APFPaper5.K1.SideAndRing.held (readsCell (secondOf z)) →
      ¬ APFPaper5.K1.SideAndRing.held (readsCell (secondOf (revKnockSecond z)))) := by
  rw [(the_second_knock_runs_the_second_part_and_leaves_the_first z).1]
  exact ⟨APFSib.ReversibleRingThm.where_the_ring_is_settled_the_knock_is_the_carriers_quarter_turn _,
    APFSib.ReversibleRingThm.where_the_ring_is_not_settled_the_knock_leaves_it_not_settled _⟩

/-- Part (C) in the context of two, joined. -/
theorem in_the_context_of_two_the_rings_that_erase_nothing_keep_no_record_and_the_knocks_erase_nothing_and_keep_the_sides :
    (APFMark.Words.keptFrag twoModulators twoModulators twoModulators
        (APFMark.Words.Fr.wire twoModulators firstRevRingWire) = ∅ ∧
      APFMark.Words.keptFrag twoModulators twoModulators twoModulators
        (APFMark.Words.Fr.wire twoModulators secondRevRingWire) = ∅) ∧
    (∀ x y : St twoModulators,
      APFMark.Words.InClass twoModulators (revKnockFirst (revKnockSecond x)) =
        APFMark.Words.InClass twoModulators (revKnockFirst (revKnockSecond y)) →
      APFMark.Words.InClass twoModulators x = APFMark.Words.InClass twoModulators y) ∧
    (∀ z : St twoModulators,
      sideAt twoModulators.dims twoModulators.content 0 (revKnockFirst z) =
          sideAt twoModulators.dims twoModulators.content 0 (knockFirst z) ∧
        sideAt twoModulators.dims twoModulators.content 1 (revKnockSecond z) =
          sideAt twoModulators.dims twoModulators.content 1 (knockSecond z)) :=
  ⟨each_ring_keeps_no_record, the_two_knocks_together_erase_nothing,
    fun z => ⟨(the_first_knock_and_the_sides z).1, (the_second_knock_and_the_sides z).1⟩⟩

end APFSib.ReversibleRingTwo
