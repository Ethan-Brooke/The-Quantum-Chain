/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-28; not gated, not reviewed)
name: APFSib_a_ring_of_the_modulator_that_erases_nothing_its_knock_turns_the_places_side_erases_nothing_and_is_the_quarter_turn_where_the_ring_is_settled_but_it_never_settles
title: Part (C) of the check of the ruling of 2026-11-18 14:37 HST. A ring of the modulator's context that erases nothing: one step of it keeps no record and erases nothing, and its knock (the feed-back, then that step) turns the place's side as the knock of pass 204 does, keeps a side held by its record, erases nothing, and on the four settled states reads as that knock, so it is the carrier's quarter turn there; but a state that is not settled is never settled by it
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 08:11 Pacific, "Yes", to the builder's check of the ruling of
 2026-11-18 14:37 HST (MSG_145, part (C)): "a ring that erases nothing … whether the knock still turns its
 place's side, and whether your two bridges (row 92) and the quarter turn read off the modulator survive a ring
 that does not settle". Pass 204 (the modulator as wires, its knock read as the archive's knock), pass 207 (the
 two outputs read as signs, the carrier's quarter turn), the world of marks in word form (what a wire keeps,
 what can follow). This seat's E-S2 file (row 92).
status: Theorems about the SUPPLIED modulator's context with a SUPPLIED ring of this seat's
 (Def_APFSib_ARingOfTheModulatorThatErasesNothingAndItsKnockTheFeedBackThenOneStepOfIt). No declared input is
 used. The values of the archive's ring on the 512 cases of an input and eight ring values are checked in the
 kernel by decide.
statement: in words. In the modulator's context, with the ring of this seat's Def file in place of the archive's:
 1. One step of the ring reads, on values, as revRingB of the cell inside the mark and the eight ring values;
    revRingInvB undoes it.
 2. One step of the ring changes no side, so it keeps no record; and it erases nothing: two states whose images
    have one profile have one profile.
 3. Its knock leaves the place's own cell as it is, turns the cell inside the mark over, and so leaves the side as
    the knock of pass 204 does: marked exactly when the own cell or the cell inside the mark was marked. From the
    state with nothing drawn it turns the side over. Held by its record, the side stays.
 4. Its knock erases nothing.
 5. On a state where the archive's ring is settled, its knock reads as the knock of pass 204, cell by cell; so it
    leaves the ring settled, and on the two outputs read as signs it is the carrier's quarter turn.
 6. On a state where the archive's ring is not settled, its knock leaves it not settled. So it never settles.
 7. The theorem of the file joins 2 to 6.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged. This rules nothing. Row 92's
 theorems speak of the feed-back alone, which is unchanged here, so they are not restated. What the ring loses is
 the settling: by 4 and 6 it takes no two profiles to one, and so it cannot bring an unsettled state to a settled
 one.
-/
import Definitions.Def_APFSib_ARingOfTheModulatorThatErasesNothingAndItsKnockTheFeedBackThenOneStepOfIt
import Theorems.Thm_APFMark_a_knock_of_the_modulator_read_as_signs_is_the_carriers_quarter_turn_knocking_two_together_changes_none_of_the_carriers_records_and_knocking_one_alone_changes_a_cross_term
import Theorems.Thm_APFMark_in_the_world_of_marks_in_word_form_what_can_follow_is_the_foundations_own_class_a_knock_can_follow_every_state_and_bills_one_record_and_a_word_that_keeps_no_record_changes_no_side

set_option autoImplicit false
open LawsOfForm APFMark.Inside APFSib.ReversibleRing

namespace APFSib.ReversibleRingThm

theorem value_apart (dims : Nat × Nat) (z : APFMark.Listed.St dims) (e f : Expr) :
    value (drawCell dims z (apart e f)) = xor (value (drawCell dims z e)) (value (drawCell dims z f)) := by
  show (!(!(value (drawCell dims z e) || value (drawCell dims z f)) ||
    !(!value (drawCell dims z e) || !value (drawCell dims z f)))) = _
  cases value (drawCell dims z e) <;> cases value (drawCell dims z f) <;> rfl

theorem ring_reads (w : St modulator) :
    readsCell (runWire modulator.dims revRingWire w) = ((readsCell w).1, revRingB (readsCell w).1 (readsCell w).2) := by
  refine Prod.ext rfl (funext fun k => ?_)
  fin_cases k
  · show value (drawCell modulator.dims w (.cross (apart (.var 3) (.var 1)))) = !(xor (value (drawCell modulator.dims w (.var 3))) (value (drawCell modulator.dims w (.var 1))))
    show (!(value (drawCell modulator.dims w (apart (.var 3) (.var 1))))) = _
    rw [value_apart]
  · show value (drawCell modulator.dims w (.var 2)) = value (drawCell modulator.dims w (.var 2))
    rfl
  · show value (drawCell modulator.dims w (.cross (apart (.var 4) (.var 1)))) = !(xor (value (drawCell modulator.dims w (.var 4))) (value (drawCell modulator.dims w (.var 1))))
    show (!(value (drawCell modulator.dims w (apart (.var 4) (.var 1))))) = _
    rw [value_apart]
  · show value (drawCell modulator.dims w (.cross (apart (.var 5) (.var 1)))) = !(xor (value (drawCell modulator.dims w (.var 5))) (value (drawCell modulator.dims w (.var 1))))
    show (!(value (drawCell modulator.dims w (apart (.var 5) (.var 1))))) = _
    rw [value_apart]
  · show value (drawCell modulator.dims w (.cross (apart (.var 7) (.var 1)))) = !(xor (value (drawCell modulator.dims w (.var 7))) (value (drawCell modulator.dims w (.var 1))))
    show (!(value (drawCell modulator.dims w (apart (.var 7) (.var 1))))) = _
    rw [value_apart]
  · show value (drawCell modulator.dims w (.var 6)) = value (drawCell modulator.dims w (.var 6))
    rfl
  · show value (drawCell modulator.dims w (apart (.var 8) (.var 1))) = xor (value (drawCell modulator.dims w (.var 8))) (value (drawCell modulator.dims w (.var 1)))
    rw [value_apart]
  · show value (drawCell modulator.dims w (apart (.var 9) (.var 1))) = xor (value (drawCell modulator.dims w (.var 9))) (value (drawCell modulator.dims w (.var 1)))
    rw [value_apart]

theorem eta8 (r : Fin 8 → Bool) : r = ![r 0, r 1, r 2, r 3, r 4, r 5, r 6, r 7] := by
  funext k; fin_cases k <;> rfl

theorem inv_ok (a : Bool) (r : Fin 8 → Bool) : revRingInvB a (revRingB a r) = r := by
  funext k
  fin_cases k <;> simp [revRingInvB, revRingB]

theorem agree_key : ∀ a b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
    eightStep a ![b0, b1, b2, b3, b4, b5, b6, b7] = ![b0, b1, b2, b3, b4, b5, b6, b7] →
    revRingB (!a) ![b0, b1, b2, b3, b4, b5, b6, b7] = settle eightStep (!a) 4 ![b0, b1, b2, b3, b4, b5, b6, b7] := by
  decide

theorem agree (a : Bool) (r : Fin 8 → Bool) (h : eightStep a r = r) :
    revRingB (!a) r = settle eightStep (!a) 4 r := by
  rw [eta8 r] at h ⊢
  exact agree_key a _ _ _ _ _ _ _ _ h

theorem not_settled_stays_key : ∀ a b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
    eightStep (!a) (revRingB (!a) ![b0, b1, b2, b3, b4, b5, b6, b7]) =
      revRingB (!a) ![b0, b1, b2, b3, b4, b5, b6, b7] →
    eightStep a ![b0, b1, b2, b3, b4, b5, b6, b7] = ![b0, b1, b2, b3, b4, b5, b6, b7] := by
  decide

theorem settled_stays_key : ∀ a b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
    eightStep a ![b0, b1, b2, b3, b4, b5, b6, b7] = ![b0, b1, b2, b3, b4, b5, b6, b7] →
    eightStep (!a) (revRingB (!a) ![b0, b1, b2, b3, b4, b5, b6, b7]) =
      revRingB (!a) ![b0, b1, b2, b3, b4, b5, b6, b7] := by
  decide

/-- 2. One step of the ring changes no side. -/
theorem a_step_of_the_ring_changes_no_side (z : St modulator) :
    sideAt modulator.dims modulator.content 0 (runWire modulator.dims revRingWire z) =
      sideAt modulator.dims modulator.content 0 z := rfl

/-- 2. So it keeps no record. -/
theorem a_step_of_the_ring_keeps_no_record :
    APFMark.Words.keptFrag modulator modulator modulator (APFMark.Words.Fr.wire modulator revRingWire) = ∅ := by
  ext i
  simp only [Finset.notMem_empty, iff_false]
  intro hi
  obtain ⟨z, hz⟩ := (APFMark.Words.what_a_wire_keeps modulator revRingWire i).mp hi
  fin_cases i
  exact hz (a_step_of_the_ring_changes_no_side z)

/-- 2. One step of the ring erases nothing. -/
theorem a_step_of_the_ring_erases_nothing (x y : St modulator)
    (h : APFMark.Words.InClass modulator (runWire modulator.dims revRingWire x) =
      APFMark.Words.InClass modulator (runWire modulator.dims revRingWire y)) :
    APFMark.Words.InClass modulator x = APFMark.Words.InClass modulator y := by
  rw [APFMark.Words.two_states_have_the_same_profile_exactly_when_they_agree_in_value_at_every_cell] at h ⊢
  obtain ⟨h1, h2⟩ := h
  have hr : readsCell (runWire modulator.dims revRingWire x) = readsCell (runWire modulator.dims revRingWire y) :=
    Prod.ext (h2 0) (funext fun k => h2 k.succ)
  rw [ring_reads, ring_reads] at hr
  obtain ⟨ha, e⟩ := Prod.mk.inj hr
  have hb : (readsCell x).2 = (readsCell y).2 := by
    rw [ha] at e
    rw [← inv_ok (readsCell y).1 (readsCell x).2, e, inv_ok]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · fin_cases i
    exact h1 0
  · refine Fin.cases ?_ (fun k => ?_) j
    · exact ha
    · exact congrFun hb k

/-- 3. The knock leaves the place's own cell as it is. -/
theorem the_knock_leaves_the_places_own_cell (z : St modulator) : (revKnock z).1 = z.1 := by
  funext i
  fin_cases i
  rfl

/-- 1 and 3. The knock reads, on values, as the cell inside the mark turned over, then the ring. -/
theorem the_knock_reads_as_the_cell_turned_then_the_ring (z : St modulator) :
    readsCell (revKnock z) = (!(readsCell z).1, revRingB (!(readsCell z).1) (readsCell z).2) := by
  have f1 : value ((runWire modulator.dims (feedBack modulator 0 0) z).2 0) = !(value (z.2 0)) :=
    the_feed_back_of_a_mark_turns_the_cell_inside_it_over modulator 0 0
      the_modulators_place_has_a_mark_with_its_cell_inside z
  have f2 : (readsCell (runWire modulator.dims (feedBack modulator 0 0) z)).2 = (readsCell z).2 := by
    funext k
    fin_cases k <;> rfl
  have e := ring_reads (runWire modulator.dims (feedBack modulator 0 0) z)
  have f1' : (readsCell (runWire modulator.dims (feedBack modulator 0 0) z)).1 = !(readsCell z).1 := f1
  rw [f1', f2] at e
  exact e

/-- 3. The side after the knock: marked exactly when the own cell or the cell inside the mark was marked. -/
theorem the_side_after_the_knock (z : St modulator) :
    sideAt modulator.dims modulator.content 0 (revKnock z) = (value (z.1 0) || value (z.2 0)) := by
  have e := congrArg Prod.fst (the_knock_reads_as_the_cell_turned_then_the_ring z)
  have e' : value ((revKnock z).2 0) = !(value (z.2 0)) := e
  show (value ((revKnock z).1 0) || !(value ((revKnock z).2 0))) = _
  rw [the_knock_leaves_the_places_own_cell, e', Bool.not_not]

/-- 3. It leaves the side as the knock of pass 204 does. -/
theorem the_side_after_the_knock_is_the_side_after_the_archives_knock (z : St modulator) :
    sideAt modulator.dims modulator.content 0 (revKnock z) =
      sideAt modulator.dims modulator.content 0 (knockIn cellIn z) := by
  rw [the_side_after_the_knock, the_side_after_a_knock]

/-- 3. From the state with nothing drawn the knock turns the side over. -/
theorem from_nothing_the_knock_turns_the_side_over :
    sideAt modulator.dims modulator.content 0 ((fun _ => Form.blank, fun _ => Form.blank) : St modulator) = true ∧
      sideAt modulator.dims modulator.content 0
        (revKnock ((fun _ => Form.blank, fun _ => Form.blank) : St modulator)) = false := by
  decide

/-- 3. Held by its record, the side stays through the knock. -/
theorem held_by_its_record_the_side_stays (z : St modulator) (hk : value (z.1 0) = true) :
    sideAt modulator.dims modulator.content 0 (revKnock z) = sideAt modulator.dims modulator.content 0 z := by
  rw [the_side_after_the_knock, hk]
  show true = (value (z.1 0) || !(value (z.2 0)))
  rw [hk]
  rfl

/-- 4. The knock erases nothing. -/
theorem the_knock_erases_nothing (x y : St modulator)
    (h : APFMark.Words.InClass modulator (revKnock x) = APFMark.Words.InClass modulator (revKnock y)) :
    APFMark.Words.InClass modulator x = APFMark.Words.InClass modulator y := by
  rw [APFMark.Words.two_states_have_the_same_profile_exactly_when_they_agree_in_value_at_every_cell] at h ⊢
  obtain ⟨h1, h2⟩ := h
  have hr : readsCell (revKnock x) = readsCell (revKnock y) := Prod.ext (h2 0) (funext fun k => h2 k.succ)
  rw [the_knock_reads_as_the_cell_turned_then_the_ring, the_knock_reads_as_the_cell_turned_then_the_ring] at hr
  have ha' : (!(readsCell x).1) = !(readsCell y).1 := congrArg Prod.fst hr
  have ha : (readsCell x).1 = (readsCell y).1 := by simpa using ha'
  have hb : (readsCell x).2 = (readsCell y).2 := by
    have e := congrArg Prod.snd hr
    simp only at e
    rw [ha] at e
    rw [← inv_ok (!(readsCell y).1) (readsCell x).2, e, inv_ok]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have e := h1 i
    rw [the_knock_leaves_the_places_own_cell, the_knock_leaves_the_places_own_cell] at e
    exact e
  · refine Fin.cases ?_ (fun k => ?_) j
    · exact ha
    · exact congrFun hb k

/-- 5. On a settled state the knock reads as the knock of pass 204, cell by cell. -/
theorem where_the_ring_is_settled_the_knock_reads_as_the_archives_knock (z : St modulator)
    (hz : APFPaper5.K1.SideAndRing.held (readsCell z)) :
    readsCell (revKnock z) = readsCell (knockIn cellIn z) := by
  rw [the_knock_reads_as_the_cell_turned_then_the_ring, a_knock_given_the_cell_reads_as_the_archives_knock]
  show (!(readsCell z).1, revRingB (!(readsCell z).1) (readsCell z).2) =
    (!(readsCell z).1, settle eightStep (!(readsCell z).1) 4 (readsCell z).2)
  rw [agree (readsCell z).1 (readsCell z).2 hz]

/-- 5. So it leaves the ring settled. -/
theorem where_the_ring_is_settled_the_knock_leaves_it_settled (z : St modulator)
    (hz : APFPaper5.K1.SideAndRing.held (readsCell z)) :
    APFPaper5.K1.SideAndRing.held (readsCell (revKnock z)) := by
  rw [where_the_ring_is_settled_the_knock_reads_as_the_archives_knock z hz]
  exact (with_the_ring_settled_one_knock_is_a_quarter_turn_of_the_two_outputs z hz).1

/-- 5. And on the two outputs read as signs it is the carrier's quarter turn. -/
theorem where_the_ring_is_settled_the_knock_is_the_carriers_quarter_turn (z : St modulator)
    (hz : APFPaper5.K1.SideAndRing.held (readsCell z)) :
    outputsAsCoords (revKnock z) = APFPaper5.K3.coordQuarter (outputsAsCoords z) := by
  have e : outputsAsCoords (revKnock z) = outputsAsCoords (knockIn cellIn z) := by
    unfold outputsAsCoords
    rw [where_the_ring_is_settled_the_knock_reads_as_the_archives_knock z hz]
  rw [e]
  exact with_the_ring_settled_a_knock_is_the_carriers_quarter_turn_of_the_two_outputs z hz

/-- 6. Where the ring is not settled, the knock leaves it not settled. -/
theorem where_the_ring_is_not_settled_the_knock_leaves_it_not_settled (z : St modulator)
    (hz : ¬ APFPaper5.K1.SideAndRing.held (readsCell z)) :
    ¬ APFPaper5.K1.SideAndRing.held (readsCell (revKnock z)) := by
  intro h
  apply hz
  rw [the_knock_reads_as_the_cell_turned_then_the_ring] at h
  have h' : eightStep (!(readsCell z).1) (revRingB (!(readsCell z).1) (readsCell z).2) =
      revRingB (!(readsCell z).1) (readsCell z).2 := h
  show eightStep (readsCell z).1 (readsCell z).2 = (readsCell z).2
  rw [eta8 (readsCell z).2] at h' ⊢
  exact not_settled_stays_key _ _ _ _ _ _ _ _ _ h'

/-- 6. So no number of knocks settles a state that is not settled. -/
theorem no_number_of_knocks_settles_a_state_that_is_not_settled (n : Nat) (z : St modulator)
    (hz : ¬ APFPaper5.K1.SideAndRing.held (readsCell z)) :
    ¬ APFPaper5.K1.SideAndRing.held (readsCell (revKnock^[n] z)) := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact where_the_ring_is_not_settled_the_knock_leaves_it_not_settled _ ih

/-- Part (C), joined. -/
theorem a_ring_that_erases_nothing_keeps_the_side_the_bridges_feed_back_and_the_quarter_turn_but_never_settles :
    APFMark.Words.keptFrag modulator modulator modulator (APFMark.Words.Fr.wire modulator revRingWire) = ∅ ∧
    (∀ x y : St modulator,
      APFMark.Words.InClass modulator (runWire modulator.dims revRingWire x) =
        APFMark.Words.InClass modulator (runWire modulator.dims revRingWire y) →
      APFMark.Words.InClass modulator x = APFMark.Words.InClass modulator y) ∧
    (∀ z : St modulator, sideAt modulator.dims modulator.content 0 (revKnock z) =
      sideAt modulator.dims modulator.content 0 (knockIn cellIn z)) ∧
    (∀ x y : St modulator,
      APFMark.Words.InClass modulator (revKnock x) = APFMark.Words.InClass modulator (revKnock y) →
      APFMark.Words.InClass modulator x = APFMark.Words.InClass modulator y) ∧
    (∀ z : St modulator, APFPaper5.K1.SideAndRing.held (readsCell z) →
      outputsAsCoords (revKnock z) = APFPaper5.K3.coordQuarter (outputsAsCoords z)) ∧
    (∀ (n : Nat) (z : St modulator), ¬ APFPaper5.K1.SideAndRing.held (readsCell z) →
      ¬ APFPaper5.K1.SideAndRing.held (readsCell (revKnock^[n] z))) :=
  ⟨a_step_of_the_ring_keeps_no_record, a_step_of_the_ring_erases_nothing,
    the_side_after_the_knock_is_the_side_after_the_archives_knock, the_knock_erases_nothing,
    where_the_ring_is_settled_the_knock_is_the_carriers_quarter_turn,
    no_number_of_knocks_settles_a_state_that_is_not_settled⟩

end APFSib.ReversibleRingThm
