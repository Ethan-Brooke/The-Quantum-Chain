/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFMark_places_that_read_one_another_every_hold_step_of_K1_is_drawn_by_a_wire_the_quarter_turn_comes_round_in_four_on_every_row_and_Spencer_Browns_knock_is_a_crossing_and_four_steps_of_one_wire
title: In the world of several places with places that read one another: what a wire draws reads as the archive's evaluation; a process that works place by place is a wire; with wires among what can follow, two states are told apart exactly as before; every hold step of K1 is drawn by a wire; the quarter turn of a pair of places comes round in four on every row and in no fewer, and no process that works place by place reads as it; and Spencer-Brown's knock is the crossing of the side followed by four steps of one wire
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's words of 2026-11-26, 07:28 Pacific time ("Yes, let’s keep going and bring as much of
 our other work in here as we can - keep an eye on the inputs, I want to know if some branch of our tree
 is not well defined. Also look for opportunities to prove a definition from existing machinery."). A
 direction. No ruling.
 CONSULTED FIRST. Def_LawsOfForm_Algebra (the archive's). Thm_APFPaper5_K1_a_hold_that_settles_moves_
 nothing_... (pass 182) and Thm_APFPaper5_K1_moves_iff_quarter_turn for the quarter turn of a pair on
 readings. Thm_APFMark_Spencer_Browns_modulator_drawn_on_a_row_of_nine_places_... (pass 199) for the
 knock as drawn. Thm_APFMark_the_world_of_several_places_meets_the_declared_forms_... (pass 197) for
 what tells two states apart.
status: every theorem is said of SUPPLIED data: the world of pass 197 with wires supplied. That a place
 may be redrawn from other places follows from nothing in the declared forms; the places of pass 197
 were supplied as kept apart, and the forms were checked of its protocols, which work place by place.
 A wire is not a protocol here. Nothing here follows from the declared forms.
statement: PART 1. A place drawn on a row; what a row reads at a place; what is drawn reads as the
 archive's evaluation; rows that read alike read alike after any wire; an arrangement drawn on a row is
 itself; a hole drawn at a place; a process that works place by place is a wire; with wires among what
 can follow, two states are told apart exactly as before. PART 2. A hold wire reads as the hold step of
 K1; the three cases; what the exchange wire draws. PART 3. The quarter turn: two never read as before;
 four read as before; one does not; three do not; no process that works place by place reads as it.
 PART 4. The ring wire at the side and at the ring; any number of steps; the knock as drawn is the
 crossing of the side followed by four steps of the ring wire.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFMark_PlacesThatReadOneAnotherAndTheSidesAProcessCanChange
import Definitions.Def_APFMark_SpencerBrownsModulatorDrawnOnARowOfNinePlaces
import Theorems.Thm_APFPaper5_K1_a_hold_that_settles_moves_nothing_one_that_undoes_itself_is_back_in_two_steps_and_the_quarter_turn_is_two_such_that_do_not_commute
import Theorems.Thm_APFMark_the_world_of_several_places_meets_the_declared_forms_costs_add_and_A2_keeps_exactly_what_the_occupant_carries
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Function.Iterate

set_option autoImplicit false
namespace APFMark.Places

open LawsOfForm

/-! ## Part 1. What a wire draws -/

/-- A place drawn on a row is what the row has there. -/
theorem a_place_drawn_on_a_row_is_what_the_row_has_there (g : Nat) (x : Row g)
    (i : Fin (g + 1)) : drawOn g x (.var i.val) = x i := by
  show (if h : i.val < g + 1 then x ⟨i.val, h⟩ else Form.blank) = x i
  rw [dif_pos i.isLt]

/-- What a row reads at a place is the value there. -/
theorem what_a_row_reads_at_a_place (g : Nat) (x : Row g) (i : Fin (g + 1)) :
    readsOf g x i.val = value (x i) := by
  show (if h : i.val < g + 1 then value (x ⟨i.val, h⟩) else false) = value (x i)
  rw [dif_pos i.isLt]

/-- What is drawn reads as the archive's evaluation of the expression at what the row reads. -/
theorem what_is_drawn_reads_as_the_archives_evaluation (g : Nat) (x : Row g) (e : Expr) :
    value (drawOn g x e) = eval (readsOf g x) e := by
  induction e with
  | blank => rfl
  | var n =>
    show value (if h : n < g + 1 then x ⟨n, h⟩ else Form.blank) =
      (if h : n < g + 1 then value (x ⟨n, h⟩) else false)
    by_cases h : n < g + 1
    · rw [dif_pos h, dif_pos h]
    · rw [dif_neg h, dif_neg h]
      rfl
  | cross a ih =>
    show (!(value (drawOn g x a))) = !(eval (readsOf g x) a)
    rw [ih]
  | beside a b iha ihb =>
    show (value (drawOn g x a) || value (drawOn g x b)) =
      (eval (readsOf g x) a || eval (readsOf g x) b)
    rw [iha, ihb]

/-- Rows that read alike read alike after any wire. -/
theorem rows_that_read_alike_read_alike_after_any_wire (g : Nat) (w : Wire g) (x y : Row g)
    (h : ∀ i, value (x i) = value (y i)) (i : Fin (g + 1)) :
    value (runWire g w x i) = value (runWire g w y i) := by
  have e : readsOf g x = readsOf g y := by
    funext n
    show (if h : n < g + 1 then value (x ⟨n, h⟩) else false) =
      (if h : n < g + 1 then value (y ⟨n, h⟩) else false)
    by_cases hn : n < g + 1
    · rw [dif_pos hn, dif_pos hn]
      exact h ⟨n, hn⟩
    · rw [dif_neg hn, dif_neg hn]
  show value (drawOn g x (w i)) = value (drawOn g y (w i))
  rw [what_is_drawn_reads_as_the_archives_evaluation,
    what_is_drawn_reads_as_the_archives_evaluation, e]

/-- An arrangement drawn on a row is itself. -/
theorem an_arrangement_drawn_on_a_row_is_itself (g : Nat) (x : Row g) (a : Form) :
    drawOn g x (embed a) = a := by
  induction a with
  | blank => rfl
  | cross a ih =>
    show Form.cross (drawOn g x (embed a)) = Form.cross a
    rw [ih]
  | beside a b iha ihb =>
    show Form.beside (drawOn g x (embed a)) (drawOn g x (embed b)) = Form.beside a b
    rw [iha, ihb]

/-- A hole drawn at a place is the hole filled with what the row has there. -/
theorem a_hole_drawn_at_a_place_is_the_hole_filled_with_what_is_there (g : Nat) (x : Row g)
    (i : Fin (g + 1)) (c : Hole) : drawOn g x (holeExpr i.val c) = fill c (x i) := by
  induction c with
  | here => exact a_place_drawn_on_a_row_is_what_the_row_has_there g x i
  | under c ih =>
    show Form.cross (drawOn g x (holeExpr i.val c)) = Form.cross (fill c (x i))
    rw [ih]
  | before c b ih =>
    show Form.beside (drawOn g x (holeExpr i.val c)) (drawOn g x (embed b)) =
      Form.beside (fill c (x i)) b
    rw [ih, an_arrangement_drawn_on_a_row_is_itself]
  | after b c ih =>
    show Form.beside (drawOn g x (embed b)) (drawOn g x (holeExpr i.val c)) =
      Form.beside b (fill c (x i))
    rw [ih, an_arrangement_drawn_on_a_row_is_itself]

/-- A process that works place by place is a wire. -/
theorem a_process_that_works_place_by_place_is_a_wire (g : Nat) (c : Proc g) (x : Row g) :
    runWire g (wireOf g c) x = runProc g c x := by
  funext i
  exact a_hole_drawn_at_a_place_is_the_hole_filled_with_what_is_there g x i (c i)

/-- With wires among what can follow, two states are told apart exactly as before: when they differ in
value at some place. The physical state of pass 197 is unchanged by adding wires. -/
theorem with_wires_among_what_can_follow_two_states_are_told_apart_exactly_as_before (g : Nat)
    (x y : Row g) : followsWire g x = followsWire g y ↔ ∀ i, value (x i) = value (y i) := by
  constructor
  · intro h
    apply (two_states_have_the_same_profile_exactly_when_they_agree_in_value_at_every_place g x
      y).mp
    funext c
    have ex : followsWire g x (wireOf g c) = follows g x c := by
      show (∀ i, value (runWire g (wireOf g c) x i) = true) = (∀ i, value (fill (c i) (x i)) = true)
      rw [a_process_that_works_place_by_place_is_a_wire]
      rfl
    have ey : followsWire g y (wireOf g c) = follows g y c := by
      show (∀ i, value (runWire g (wireOf g c) y i) = true) = (∀ i, value (fill (c i) (y i)) = true)
      rw [a_process_that_works_place_by_place_is_a_wire]
      rfl
    rw [← ex, ← ey]
    exact congrFun h (wireOf g c)
  · intro h
    funext w
    apply propext
    constructor
    · intro hx i
      rw [← rows_that_read_alike_read_alike_after_any_wire g w x y h i]
      exact hx i
    · intro hy i
      rw [rows_that_read_alike_read_alike_after_any_wire g w x y h i]
      exact hy i

/-! ## Part 2. The hold steps of K1 are drawn by wires -/

/-- A hold wire reads as the hold step of K1: the places rearranged, and those marked read the other
way. -/
theorem a_hold_wire_reads_as_the_hold_step_of_K1 (g : Nat) (f : Fin (g + 1) → Bool)
    (sigma : Fin (g + 1) ≃ Fin (g + 1)) (x : Row g) :
    (fun j => value (runWire g (holdWire g f sigma) x j)) =
      APFPaper5.K1.holdStep f sigma (fun j => value (x j)) := by
  funext j
  show value (drawOn g x (if f j then Expr.cross (.var (sigma j).val) else .var (sigma j).val)) =
    xor (f j) (value (x (sigma j)))
  by_cases hf : f j = true
  · rw [if_pos hf, hf]
    show (!(value (drawOn g x (.var (sigma j).val)))) = xor true (value (x (sigma j)))
    rw [a_place_drawn_on_a_row_is_what_the_row_has_there]
    cases value (x (sigma j)) <;> rfl
  · have hf' : f j = false := by
      cases h : f j
      · rfl
      · exact absurd h hf
    rw [if_neg hf, hf', a_place_drawn_on_a_row_is_what_the_row_has_there]
    cases value (x (sigma j)) <;> rfl

/-- The wire that exchanges two places reads as the exchange of K1. -/
theorem the_exchange_wire_reads_as_the_exchange_of_K1 (g : Nat) (i k : Fin (g + 1)) (x : Row g) :
    (fun j => value (runWire g (swapWire g i k) x j)) =
      APFPaper5.K1.exchange i k (fun j => value (x j)) :=
  a_hold_wire_reads_as_the_hold_step_of_K1 g _ _ x

/-- The wire that crosses a place reads as turning it over. -/
theorem the_crossing_wire_reads_as_turning_the_place_over (g : Nat) (i : Fin (g + 1))
    (x : Row g) :
    (fun j => value (runWire g (crossWire g i) x j)) =
      APFPaper5.K1.turnOver i (fun j => value (x j)) :=
  a_hold_wire_reads_as_the_hold_step_of_K1 g _ _ x

/-- The quarter wire reads as the quarter turn of K1. -/
theorem the_quarter_wire_reads_as_the_quarter_turn_of_K1 (g : Nat) (i k : Fin (g + 1))
    (x : Row g) :
    (fun j => value (runWire g (quarterWire g i k) x j)) =
      APFPaper5.K1.quarterOn i k (fun j => value (x j)) :=
  a_hold_wire_reads_as_the_hold_step_of_K1 g _ _ x

/-- What the exchange wire draws at a place: what the row has at the place exchanged with it. -/
theorem what_the_exchange_wire_draws (g : Nat) (i k : Fin (g + 1)) (x : Row g)
    (j : Fin (g + 1)) : runWire g (swapWire g i k) x j = x (Equiv.swap i k j) :=
  a_place_drawn_on_a_row_is_what_the_row_has_there g x (Equiv.swap i k j)

/-! ## Part 3. The quarter turn of a pair of places -/

/-- Two quarter turns never read as before. Pass 182's theorem, on rows. -/
theorem two_quarter_turns_never_read_as_before (g : Nat) (i k : Fin (g + 1)) (hne : i ≠ k)
    (x : Row g) :
    (fun j => value (runWire g (quarterWire g i k) (runWire g (quarterWire g i k) x) j)) ≠
      fun j => value (x j) := by
  rw [the_quarter_wire_reads_as_the_quarter_turn_of_K1,
    the_quarter_wire_reads_as_the_quarter_turn_of_K1]
  exact
    (APFPaper5.K1.the_quarter_turn_is_two_holds_that_each_undo_themselves_and_do_not_commute i k
      hne).2.2.2.2.2 _

/-- One quarter turn does not read as before. -/
theorem one_quarter_turn_does_not_read_as_before (g : Nat) (i k : Fin (g + 1)) (hne : i ≠ k)
    (x : Row g) :
    (fun j => value (runWire g (quarterWire g i k) x j)) ≠ fun j => value (x j) := by
  rw [the_quarter_wire_reads_as_the_quarter_turn_of_K1]
  intro e
  obtain ⟨a1, a2, _⟩ := APFPaper5.K1.quarterOn_apply i k hne (fun j => value (x j))
  have h1 : (!(value (x k))) = value (x i) := a1.symm.trans (congrFun e i)
  have h2 : value (x i) = value (x k) := a2.symm.trans (congrFun e k)
  rw [h2] at h1
  revert h1
  cases value (x k) <;> decide

/-- Four quarter turns of a reading are the reading. -/
theorem four_quarter_turns_of_a_reading_are_the_reading {D : Type*} [DecidableEq D] (d1 d2 : D)
    (hne : d1 ≠ d2) (v : D → Bool) :
    APFPaper5.K1.quarterOn d1 d2 (APFPaper5.K1.quarterOn d1 d2
      (APFPaper5.K1.quarterOn d1 d2 (APFPaper5.K1.quarterOn d1 d2 v))) = v := by
  funext c
  obtain ⟨a1, a2⟩ := APFPaper5.K1.quarterOn_two_steps_turn_both_over d1 d2 hne
    (APFPaper5.K1.quarterOn d1 d2 (APFPaper5.K1.quarterOn d1 d2 v))
  obtain ⟨b1, b2⟩ := APFPaper5.K1.quarterOn_two_steps_turn_both_over d1 d2 hne v
  by_cases hc1 : c = d1
  · rw [hc1, a1, b1, Bool.not_not]
  · by_cases hc2 : c = d2
    · rw [hc2, a2, b2, Bool.not_not]
    · rw [(APFPaper5.K1.quarterOn_apply d1 d2 hne _).2.2 c hc1 hc2,
        (APFPaper5.K1.quarterOn_apply d1 d2 hne _).2.2 c hc1 hc2,
        (APFPaper5.K1.quarterOn_apply d1 d2 hne _).2.2 c hc1 hc2,
        (APFPaper5.K1.quarterOn_apply d1 d2 hne _).2.2 c hc1 hc2]

/-- Four quarter turns read as before, on every row. -/
theorem four_quarter_turns_read_as_before (g : Nat) (i k : Fin (g + 1)) (hne : i ≠ k)
    (x : Row g) :
    (fun j => value (runWire g (quarterWire g i k) (runWire g (quarterWire g i k)
      (runWire g (quarterWire g i k) (runWire g (quarterWire g i k) x))) j)) =
      fun j => value (x j) := by
  rw [the_quarter_wire_reads_as_the_quarter_turn_of_K1,
    the_quarter_wire_reads_as_the_quarter_turn_of_K1,
    the_quarter_wire_reads_as_the_quarter_turn_of_K1,
    the_quarter_wire_reads_as_the_quarter_turn_of_K1]
  exact four_quarter_turns_of_a_reading_are_the_reading i k hne _

/-- Three quarter turns do not read as before. So the readings come round in four and in no fewer, on
every row. -/
theorem three_quarter_turns_do_not_read_as_before (g : Nat) (i k : Fin (g + 1)) (hne : i ≠ k)
    (x : Row g) :
    (fun j => value (runWire g (quarterWire g i k) (runWire g (quarterWire g i k)
      (runWire g (quarterWire g i k) x)) j)) ≠ fun j => value (x j) := by
  intro e3
  apply one_quarter_turn_does_not_read_as_before g i k hne x
  have e4 := four_quarter_turns_read_as_before g i k hne x
  rw [the_quarter_wire_reads_as_the_quarter_turn_of_K1] at e4
  rw [e3] at e4
  rw [the_quarter_wire_reads_as_the_quarter_turn_of_K1]
  exact e4

/-- No process that works place by place reads as a quarter turn: what the quarter turn leaves at its
first place goes by what was at its second. -/
theorem no_process_that_works_place_by_place_reads_as_a_quarter_turn (g : Nat)
    (i k : Fin (g + 1)) (hne : i ≠ k) :
    ¬ ∃ c : Proc g, ∀ x j,
      value (runProc g c x j) = value (runWire g (quarterWire g i k) x j) := by
  rintro ⟨c, hc⟩
  have hx := hc (fun _ => Form.blank) i
  have hy := hc (single g k) i
  have e : runProc g c (fun _ => Form.blank) i = runProc g c (single g k) i := by
    show fill (c i) Form.blank = fill (c i) (if i = k then marked else Form.blank)
    rw [if_neg hne]
  have qx : value (runWire g (quarterWire g i k) (fun _ => Form.blank) i) = !(value Form.blank) :=
    (congrFun (the_quarter_wire_reads_as_the_quarter_turn_of_K1 g i k (fun _ => Form.blank))
      i).trans (APFPaper5.K1.quarterOn_apply i k hne _).1
  have qy : value (runWire g (quarterWire g i k) (single g k) i) = !(value (single g k k)) :=
    (congrFun (the_quarter_wire_reads_as_the_quarter_turn_of_K1 g i k (single g k)) i).trans
      (APFPaper5.K1.quarterOn_apply i k hne _).1
  have hs : value (single g k k) = true := by
    show value (if k = k then marked else Form.blank) = true
    rw [if_pos rfl]
    rfl
  rw [e, qx] at hx
  rw [qy, hs] at hy
  rw [hy] at hx
  exact absurd hx (by decide)

/-! ## Part 4. Spencer-Brown's ring as a wire -/

/-- The ring wire leaves the side. -/
theorem the_ring_wire_leaves_the_side (y : Row 8) : runWire 8 ringWire y 0 = y 0 := rfl

/-- At the ring, the ring wire draws the ring step of pass 199. -/
theorem at_the_ring_the_ring_wire_draws_the_ring_step (y : Row 8) :
    (fun j : Fin 8 => runWire 8 ringWire y j.succ) = ringStepDrawn (y 0) (fun j => y j.succ) := by
  funext j
  fin_cases j <;> rfl

/-- Any number of steps of the ring wire leave the side. -/
theorem any_number_of_steps_of_the_ring_wire_leave_the_side (n : Nat) (y : Row 8) :
    (runWire 8 ringWire)^[n] y 0 = y 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (the_ring_wire_leaves_the_side _).trans ih

/-- At the ring, a number of steps of the ring wire draw the settling of pass 199. -/
theorem at_the_ring_steps_of_the_ring_wire_draw_the_settling (n : Nat) (y : Row 8) :
    (fun j : Fin 8 => (runWire 8 ringWire)^[n] y j.succ) =
      settleDrawn (y 0) n (fun j => y j.succ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', at_the_ring_the_ring_wire_draws_the_ring_step,
      any_number_of_steps_of_the_ring_wire_leave_the_side, ih]
    rfl

/-- Spencer-Brown's knock, as drawn at pass 199, is the crossing of the side followed by four steps of
the ring wire. -/
theorem the_knock_as_drawn_is_the_crossing_of_the_side_and_four_steps_of_the_ring_wire
    (x : Row 8) : knockDrawn x = (runWire 8 ringWire)^[4] (crossAt 8 0 x) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · exact (any_number_of_steps_of_the_ring_wire_leave_the_side 4 (crossAt 8 0 x)).symm
  · intro j
    have e1 : knockDrawn x j.succ = settleDrawn (Form.cross (x 0)) 4 (fun j => x j.succ) j := by
      show Fin.cases (motive := fun _ => Form) (Form.cross (x 0))
        (settleDrawn (Form.cross (x 0)) 4 (fun j => x j.succ)) j.succ = _
      rw [Fin.cases_succ]
    have e2 : (fun j : Fin 8 => crossAt 8 0 x j.succ) = fun j => x j.succ := by
      funext j
      show (if j.succ = 0 then Form.cross (x j.succ) else x j.succ) = x j.succ
      rw [if_neg (Fin.succ_ne_zero j)]
    have e3 := congrFun (at_the_ring_steps_of_the_ring_wire_draw_the_settling 4 (crossAt 8 0 x)) j
    rw [e2] at e3
    rw [e1]
    exact e3.symm

end APFMark.Places
