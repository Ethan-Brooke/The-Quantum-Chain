/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-13; research for the tree under record 196)
name: APFSib_moving_the_grid_world_one_place_keeps_one_profile_one_so_by_row_540_a_number_held_at_one_place_moved_reaches_the_grid_of_three_axes_as_B01_objects
title: Moving the grid world one place keeps one profile one; so by row 540 a number held at one place, moved,
 reaches the grid of three axes as B01 objects
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 20:16: "Do both" (row 540 with places as positions, then the joint field; and
 the builder's two eight-marks questions). Used: row 540 (APFOccupant.OnTheOriginal.the_grids_end_on_the_original_
 occupant, with Obj); B01's class (APFB01.physicalClass); the budgeted class and execution of words
 (APFPaper1.Continuation: Cont, Executes, keptByFragments); the grid world (APFPaper6.MarkGrid: step, runs, act,
 made, tickField, onlyAt, resource, calibration, keptFrag, cap, InClass, gain, a_gain_is_in_the_class_iff); drawings
 (APFOriented: omult, hopBack, runDrawing); this packet's thirty-third definition file. Basis line: built against
 master 76b2c9b, BASIS 58; bears on row 540 at the grid, record 108, G′ and call 7 at the grid; no counted end
 imports it.
status: PROVED for the definitions supplied. Nothing here is an input.
statement: in words.
 1. (moving_back_undoes_moving, moving_commutes_with_ahead_and_behind, moving_a_state_back_undoes_moving,
    moving_a_record_back_undoes_moving, a_number_at_one_place_moved) Moving one place and back undoes it, and moving
    commutes with the next place and the place before along every axis.
 2. (a_tick_commutes_with_moving, a_moved_fragment_acts_on_a_moved_state_as_the_fragment_on_the_state) A tick
    commutes with moving; a moved fragment runs from a moved state exactly when the fragment runs from the state,
    and leaves the moved state of what it leaves.
 3. (moving_a_word_back_undoes_moving, a_moved_word_executes_from_the_moved_state,
    a_moved_word_executes_from_a_moved_state_exactly_when_the_word_does,
    a_moved_word_keeps_the_records_the_word_keeps_moved,
    a_moved_word_is_in_the_class_of_the_moved_state_exactly_when_the_word_is) So a moved word executes from a moved
    state exactly when the word does from the state; it keeps the records the word keeps, moved, so its bill is the
    same; and it is in the budgeted class of the moved state exactly when the word is in the class of the state.
 4. (moving_keeps_one_profile_one) So moving the world one place keeps one profile one: row 540's hwell.
 5. (a_run_of_moves_holds_a_number_at_one_place, the_place_a_run_of_moves_reaches,
    the_counts_of_a_run_of_moves_step) A run of moves holds a number at one place, at the start moved by the run's
    oriented multiplicity; the counts step as row 540 asks.
 6. (a_run_back_to_the_start_object_has_counts_nothing) Record 108's condition: a run back to the start's B01
    object has counts nothing, since a making at the start's place on an open side tells any other place apart.
 7. (the_grids_end_on_the_grid_world_for_a_number_held_at_one_place_moved) So by row 540, the B01 objects that runs
    of moves reach from a number held at one place, every record unmade, are the grid of three axes, each with the
    counts of any run that reaches it.
note: What it shows. Row 540's grid end holds on the grid world's own B01 objects with places read as positions:
 the place is a number held at one place, and a hop moves the whole world one place. Its premises are proved here:
 hwell (the world is the same at every place), D-OM on runs (runs of one oriented multiplicity leave one state),
 and record 108's condition. With packet 32 this settles where the grid's end lives: on positions, which are B01
 objects when the world is moved, not on states reached by the field's own hops. The hop here is a symmetry of the
 world, moving everything one place; it is no fragment of the world. Not by this file: the tied grid's joint field;
 a number held at more than one place; any reading of a hop of the world as a physical motion. No lane. No claim
 that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1
 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_ThePlaceMovedOneAlongAnAxisAStateOfTheGridWorldMovedOnePlaceAndAFragmentAndAWordMovedWithIt
import Theorems.Thm_APFPaper6_marks_on_the_grid_a_way_between_places_meets_marks
import Theorems.Thm_APFOccupant_K3s_end_at_a_place_and_the_grids_end_on_the_original_occupant_their_B01_premise_proved_their_record_premise_D_OM_on_families_and_on_runs

set_option autoImplicit false

namespace APFSib.MobiusOccupant.MovedGrid

open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper6.MarkGrid

/-- 1. Moving a place one along and one back leaves it where it was, either way round. -/
theorem moving_back_undoes_moving (h : Fin 3 × Bool) (p : V3) :
    movePlace (h.1, !h.2) (movePlace h p) = p ∧ movePlace h (movePlace (h.1, !h.2) p) = p := by
  obtain ⟨k, s⟩ := h
  fin_cases k <;> cases s <;> simp [movePlace, ahead, behind]

/-- 1. Moving a place commutes with the next place and the place before along any axis. -/
theorem moving_commutes_with_ahead_and_behind (h : Fin 3 × Bool) (k : Fin 3) (p : V3) :
    ahead k (movePlace h p) = movePlace h (ahead k p) ∧ behind k (movePlace h p) = movePlace h (behind k p) := by
  obtain ⟨j, s⟩ := h
  fin_cases j <;> fin_cases k <;> cases s <;> simp [movePlace, ahead, behind]

/-- 2. A tick commutes with moving the field. -/
theorem a_tick_commutes_with_moving (h : Fin 3 × Bool) (k : Fin 3) (ψ : V3 → Num4) :
    tickField k (fun p => ψ (movePlace h p)) = fun p => tickField k ψ (movePlace h p) := by
  funext p
  simp only [tickField, (moving_commutes_with_ahead_and_behind h k p).1, (moving_commutes_with_ahead_and_behind h k p).2]

/-- 2. Moving a state one place and one back leaves it as it was, either way round. -/
theorem moving_a_state_back_undoes_moving (h : Fin 3 × Bool) (x : St) :
    moveSt (h.1, !h.2) (moveSt h x) = x ∧ moveSt h (moveSt (h.1, !h.2) x) = x := by
  obtain ⟨k, s⟩ := h
  fin_cases k <;> cases s <;> constructor <;>
    refine Prod.ext (funext fun r => ?_) (funext fun p => ?_) <;>
    simp [moveSt, moveRc, movePlace, ahead, behind]

/-- 2. A place held alone, moved, is held alone at the moved place. -/
theorem a_number_at_one_place_moved (h : Fin 3 × Bool) (c : V3) (q : Num4) :
    (fun p => onlyAt c q (movePlace (h.1, !h.2) p)) = onlyAt (movePlace h c) q := by
  funext p
  simp only [onlyAt]
  by_cases e : p = movePlace h c
  · rw [if_pos e, if_pos]
    rw [e]; exact (moving_back_undoes_moving h c).1
  · rw [if_neg e, if_neg]
    intro e'
    apply e
    rw [← e']
    have := (moving_back_undoes_moving (h.1, !h.2) p).1
    simpa using this.symm

/-- 2. Moving a record one along and one back leaves it as it was, either way round. -/
theorem moving_a_record_back_undoes_moving (h : Fin 3 × Bool) (r : Rc) :
    moveRc (h.1, !h.2) (moveRc h r) = r ∧ moveRc h (moveRc (h.1, !h.2) r) = r := by
  obtain ⟨p, k, s⟩ := r
  refine ⟨?_, ?_⟩ <;> simp [moveRc, moving_back_undoes_moving]

/-- 3. A moved fragment runs from a moved state exactly when the fragment runs from the state, and leaves the moved
state of what it leaves. -/
theorem a_moved_fragment_acts_on_a_moved_state_as_the_fragment_on_the_state (h : Fin 3 × Bool) {g g' : Fin 3}
    (f : Fr g g') (x : St) :
    (runs (moveFr h f) (moveSt h x) ↔ runs f x) ∧ act (moveFr h f) (moveSt h x) = moveSt h (act f x) := by
  match f with
  | .rd p k s =>
    constructor
    · show (moveSt h x).1 (movePlace h p, k, s) = true ↔ x.1 (p, k, s) = true
      simp only [moveSt, moveRc, (moving_back_undoes_moving h p).1]
    · rfl
  | .mk p k s =>
    constructor
    · show APFPaper6.MarkWorld.SideOpen s ((moveSt h x).2 (movePlace h p)) ↔ APFPaper6.MarkWorld.SideOpen s (x.2 p)
      simp only [moveSt, (moving_back_undoes_moving h p).1]
    · show made (movePlace h p) k s (moveSt h x) = moveSt h (made p k s x)
      refine Prod.ext (funext fun r => ?_) (funext fun q => ?_)
      · simp only [made, moveSt, Function.update_apply]
        by_cases e : r = (movePlace h p, k, s)
        · rw [if_pos e, if_pos]
          rw [e]; simp only [moveRc, (moving_back_undoes_moving h p).1]
        · rw [if_neg e, if_neg]
          intro e'
          apply e
          rw [← (moving_a_record_back_undoes_moving h r).2, e']
          rfl
      · simp only [made, moveSt, (moving_back_undoes_moving h p).1]
        exact congrFun (a_number_at_one_place_moved h p _).symm q
  | .tick k =>
    constructor
    · exact Iff.rfl
    · show ((moveSt h x).1, tickField (k + 1) (moveSt h x).2) = moveSt h (x.1, tickField (k + 1) x.2)
      refine Prod.ext rfl ?_
      exact a_tick_commutes_with_moving (h.1, !h.2) (k + 1) x.2

/-- 4. Moving a fragment one along and one back leaves it as it was; so too a word. -/
theorem moving_a_word_back_undoes_moving (h : Fin 3 × Bool) {g g' : Fin 3} (w : Word Fr g g') :
    moveWord (h.1, !h.2) (moveWord h w) = w := by
  induction w with
  | nil g => rfl
  | cons f w ih =>
    show Word.cons (moveFr (h.1, !h.2) (moveFr h f)) (moveWord (h.1, !h.2) (moveWord h w)) = _
    rw [ih]
    congr 1
    match f with
    | .rd p k s => show Fr.rd (movePlace (h.1, !h.2) (movePlace h p)) k s = _; rw [(moving_back_undoes_moving h p).1]
    | .mk p k s => show Fr.mk (movePlace (h.1, !h.2) (movePlace h p)) k s = _; rw [(moving_back_undoes_moving h p).1]
    | .tick k => rfl

/-- 4. A moved word executes from a moved state to the moved end of the word's own execution. -/
theorem a_moved_word_executes_from_the_moved_state (h : Fin 3 × Bool) {g g' : Fin 3} (w : Word Fr g g') (x z : St) :
    Executes step w x z → Executes step (moveWord h w) (moveSt h x) (moveSt h z) := by
  induction w generalizing x with
  | nil g =>
    intro e
    show moveSt h x = moveSt h z
    rw [show x = z from e]
  | cons f w ih =>
    rintro ⟨y, ⟨hr, hy⟩, hw⟩
    refine ⟨moveSt h y, ⟨(a_moved_fragment_acts_on_a_moved_state_as_the_fragment_on_the_state h f x).1.2 hr, ?_⟩, ih y hw⟩
    rw [hy, (a_moved_fragment_acts_on_a_moved_state_as_the_fragment_on_the_state h f x).2]

/-- 4. So a moved word executes from a moved state exactly when the word executes from the state. -/
theorem a_moved_word_executes_from_a_moved_state_exactly_when_the_word_does (h : Fin 3 × Bool) {g g' : Fin 3}
    (w : Word Fr g g') (x : St) :
    (∃ z, Executes step (moveWord h w) (moveSt h x) z) ↔ (∃ z, Executes step w x z) := by
  constructor
  · rintro ⟨z, hz⟩
    have := a_moved_word_executes_from_the_moved_state (h.1, !h.2) _ _ _ hz
    rw [moving_a_word_back_undoes_moving, (moving_a_state_back_undoes_moving h x).1] at this
    exact ⟨_, this⟩
  · rintro ⟨z, hz⟩
    exact ⟨_, a_moved_word_executes_from_the_moved_state h w x z hz⟩

/-- 5. A moved word keeps the records the word keeps, moved. -/
theorem a_moved_word_keeps_the_records_the_word_keeps_moved (h : Fin 3 × Bool) (g : Fin 3) {g1 g2 : Fin 3}
    (w : Word Fr g1 g2) :
    APFPaper1.Continuation.keptByFragments (Rec := fun _ => Rc) keptFrag g (moveWord h w) =
      (APFPaper1.Continuation.keptByFragments (Rec := fun _ => Rc) keptFrag g w).image (moveRc h) := by
  induction w with
  | nil g => rfl
  | cons f w ih =>
    show keptFrag g _ _ (moveFr h f) ∪ APFPaper1.Continuation.keptByFragments (Rec := fun _ => Rc) keptFrag g (moveWord h w) =
      (keptFrag g _ _ f ∪ APFPaper1.Continuation.keptByFragments (Rec := fun _ => Rc) keptFrag g w).image (moveRc h)
    rw [ih, Finset.image_union]
    congr 1
    match f with
    | .rd p k s => rfl
    | .mk p k s => rfl
    | .tick k => rfl

/-- 6. A moved word is in the budgeted class of a moved state exactly when the word is in the class of the state. -/
theorem a_moved_word_is_in_the_class_of_the_moved_state_exactly_when_the_word_is (Cg : Fin 3 → NNReal)
    (h : Fin 3 × Bool) (g : Fin 3) (x : St) (w : WordFrom Fr g) :
    Cont step resource calibration Cg g (moveSt h x) (moveWordFrom h w) ↔ Cont step resource calibration Cg g x w := by
  have hc : calibration g (resource g (moveWordFrom h w)) = calibration g (resource g w) := by
    show (((APFPaper1.Continuation.keptByFragments (Rec := fun _ => Rc) keptFrag g (moveWord h w.2)).card : ℕ) : NNReal) =
      (((APFPaper1.Continuation.keptByFragments (Rec := fun _ => Rc) keptFrag g w.2).card : ℕ) : NNReal)
    rw [a_moved_word_keeps_the_records_the_word_keeps_moved, Finset.card_image_of_injective]
    intro r r' e
    have := congrArg (moveRc (h.1, !h.2)) e
    rwa [(moving_a_record_back_undoes_moving h r).1, (moving_a_record_back_undoes_moving h r').1] at this
  show ((∃ y, Executes step (moveWord h w.2) (moveSt h x) y) ∧ calibration g (resource g (moveWordFrom h w)) ≤ Cg g) ↔
    ((∃ y, Executes step w.2 x y) ∧ calibration g (resource g w) ≤ Cg g)
  rw [a_moved_word_executes_from_a_moved_state_exactly_when_the_word_does, hc]

/-- 6. **Moving keeps one profile one** (row 540's `hwell`, for moving the grid world one place). -/
theorem moving_keeps_one_profile_one (Cg : Fin 3 → NNReal) (h : Fin 3 × Bool) (g : Fin 3) (x y : St)
    (e : Cont step resource calibration Cg g x = Cont step resource calibration Cg g y) :
    Cont step resource calibration Cg g (moveSt h x) = Cont step resource calibration Cg g (moveSt h y) := by
  funext w
  have hw : moveWordFrom h (moveWordFrom (h.1, !h.2) w) = w := by
    obtain ⟨g', w'⟩ := w
    have := moving_a_word_back_undoes_moving (h.1, !h.2) w'
    simp only [Bool.not_not] at this
    show (⟨g', moveWord h (moveWord (h.1, !h.2) w')⟩ : WordFrom Fr g) = ⟨g', w'⟩
    rw [this]
  rw [← hw, propext (a_moved_word_is_in_the_class_of_the_moved_state_exactly_when_the_word_is Cg h g x _),
    propext (a_moved_word_is_in_the_class_of_the_moved_state_exactly_when_the_word_is Cg h g y _), e]

/-- 7. A run of moves of a number held at one place, every record unmade, holds it at one place. -/
theorem a_run_of_moves_holds_a_number_at_one_place (c : V3) (q : Num4) (w : List (Fin 3 × Bool)) :
    w.foldr moveSt ((fun _ => false), onlyAt c q) = ((fun _ => false), onlyAt (w.foldr movePlace c) q) := by
  induction w with
  | nil => rfl
  | cons h w ih =>
    rw [List.foldr_cons, ih, List.foldr_cons]
    exact Prod.ext rfl (a_number_at_one_place_moved h _ q)

/-- 7. The place a run of moves takes a place to is the place moved, along each axis, by the oriented multiplicity
of its drawing under the hop back. -/
theorem the_place_a_run_of_moves_reaches (w : List (Fin 3 × Bool)) (c : V3) :
    w.foldr movePlace c = ⟨c.x + APFOriented.omult APFOriented.hopBack (APFOriented.runDrawing w) (0, true),
      c.y + APFOriented.omult APFOriented.hopBack (APFOriented.runDrawing w) (1, true),
      c.z + APFOriented.omult APFOriented.hopBack (APFOriented.runDrawing w) (2, true)⟩ := by
  induction w with
  | nil => simp [APFOriented.omult, APFOriented.runDrawing]
  | cons h w ih =>
    obtain ⟨k, s⟩ := h
    rw [List.foldr_cons, ih]
    fin_cases k <;> cases s <;>
      simp [movePlace, ahead, behind, APFOriented.omult, APFOriented.runDrawing, APFOriented.hopBack] <;> ring_nf

/-- 7. The counts of a run of moves, axis by axis, step as row 540 asks: a hop with an axis adds one along it, a
hop against takes one away. -/
theorem the_counts_of_a_run_of_moves_step (h : Fin 3 × Bool) (w : List (Fin 3 × Bool)) :
    (fun k => APFOriented.omult APFOriented.hopBack (APFOriented.runDrawing (h :: w)) (k, true)) =
      (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) +
        fun k => APFOriented.omult APFOriented.hopBack (APFOriented.runDrawing w) (k, true) := by
  funext k
  obtain ⟨j, s⟩ := h
  fin_cases j <;> fin_cases k <;> cases s <;>
    simp [APFOriented.omult, APFOriented.runDrawing, APFOriented.hopBack] <;> ring

/-- 8. **Record 108's condition, for a number held at one place.** If a run of moves leaves a state that is one B01
object with the start, its counts are nothing: a making at the start's place on an open side tells any other place
apart. -/
theorem a_run_back_to_the_start_object_has_counts_nothing (C : NNReal) (hC : 1 ≤ C) (g : Fin 3) (c : V3) (q : Num4)
    (s0 : Bool) (hq : APFPaper6.MarkWorld.SideOpen s0 q) (w : List (Fin 3 × Bool))
    (e : APFB01.physicalClass (Cont step resource calibration (cap C) g) (w.foldr moveSt ((fun _ => false), onlyAt c q)) =
      APFB01.physicalClass (Cont step resource calibration (cap C) g) ((fun _ => false), onlyAt c q)) :
    (fun k => APFOriented.omult APFOriented.hopBack (APFOriented.runDrawing w) (k, true)) = 0 := by
  have hr := (Equivalence.eqvGen_iff
    (r := fun a b : St => Cont step resource calibration (cap C) g a = Cont step resource calibration (cap C) g b)
    ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩).1 (Quot.eqvGen_exact e)
  have hw := congrFun hr (gain c g s0)
  have yes : InClass C g ((fun _ => false), onlyAt c q) (gain c g s0) := by
    rw [a_gain_is_in_the_class_iff]
    refine ⟨?_, hC⟩
    show APFPaper6.MarkWorld.SideOpen s0 (onlyAt c q c)
    simp only [onlyAt, if_true]
    exact hq
  have yes' : InClass C g (w.foldr moveSt ((fun _ => false), onlyAt c q)) (gain c g s0) := by
    show Cont step resource calibration (cap C) g _ _
    rw [hw]; exact yes
  rw [a_run_of_moves_holds_a_number_at_one_place, a_gain_is_in_the_class_iff] at yes'
  obtain ⟨ho, -⟩ := yes'
  have hp : w.foldr movePlace c = c := by
    by_contra hne
    change APFPaper6.MarkWorld.SideOpen s0 (onlyAt (w.foldr movePlace c) q c) at ho
    simp only [onlyAt, if_neg (Ne.symm hne)] at ho
    cases s0 <;> rcases ho with h | h <;> exact h rfl
  rw [the_place_a_run_of_moves_reaches] at hp
  obtain ⟨cx, cy, cz⟩ := c
  simp only [V3.mk.injEq, add_eq_left] at hp
  obtain ⟨h0, h1, h2⟩ := hp
  funext k
  fin_cases k
  exacts [h0, h1, h2]

/-- 9. **The grid's end on the grid world, its places a number held at one place moved.** Moving the world one place
is a hop that keeps one profile one; runs of one oriented multiplicity leave one state; a run back to the start's
object has counts nothing. So by row 540 the B01 objects these runs reach are the grid of three axes, each with
the counts of any run that reaches it. -/
theorem the_grids_end_on_the_grid_world_for_a_number_held_at_one_place_moved (C : NNReal) (hC : 1 ≤ C) (g : Fin 3)
    (c : V3) (q : Num4) (s0 : Bool) (hq : APFPaper6.MarkWorld.SideOpen s0 q) :
    ∃ e : {p : APFOccupant.OnTheOriginal.Obj step resource calibration (cap C) g //
        ∃ w, APFB01.physicalClass (Cont step resource calibration (cap C) g)
          (w.foldr moveSt ((fun _ => false), onlyAt c q)) = p} ≃ (Fin 3 → ℤ),
      ∀ w, e ⟨APFB01.physicalClass (Cont step resource calibration (cap C) g)
          (w.foldr moveSt ((fun _ => false), onlyAt c q)), w, rfl⟩ =
        fun k => APFOriented.omult APFOriented.hopBack (APFOriented.runDrawing w) (k, true) := by
  apply APFOccupant.OnTheOriginal.the_grids_end_on_the_original_occupant step resource calibration (cap C) g moveSt
    ((fun _ => false), onlyAt c q) (fun h x y e => moving_keeps_one_profile_one (cap C) h g x y e)
    (fun w k => APFOriented.omult APFOriented.hopBack (APFOriented.runDrawing w) (k, true))
  · funext k; simp [APFOriented.omult, APFOriented.runDrawing]
  · exact the_counts_of_a_run_of_moves_step
  · intro w w' e v _
    have hpos : w.foldr movePlace c = w'.foldr movePlace c := by
      rw [the_place_a_run_of_moves_reaches, the_place_a_run_of_moves_reaches, e]
    rw [a_run_of_moves_holds_a_number_at_one_place, a_run_of_moves_holds_a_number_at_one_place, hpos]
  · exact a_run_back_to_the_start_object_has_counts_nothing C hC g c q s0 hq

end APFSib.MobiusOccupant.MovedGrid
