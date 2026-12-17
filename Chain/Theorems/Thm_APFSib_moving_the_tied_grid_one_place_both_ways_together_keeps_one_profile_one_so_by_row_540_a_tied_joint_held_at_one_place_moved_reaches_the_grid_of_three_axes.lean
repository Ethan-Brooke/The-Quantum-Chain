/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-13; research for the tree under record 196)
name: APFSib_moving_the_tied_grid_one_place_both_ways_together_keeps_one_profile_one_so_by_row_540_a_tied_joint_held_at_one_place_moved_reaches_the_grid_of_three_axes
title: Moving the tied grid one place, both ways together, keeps one profile one; so by row 540 a tied joint held at
 one place, moved, reaches the grid of three axes
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 20:16: "Do both" (row 540 with places as positions, then the joint field).
 Used: row 540 (APFOccupant.OnTheOriginal.the_grids_end_on_the_original_occupant, Obj); B01's class; Cont,
 Executes, keptByFragments; the tied grid (APFPaper6.TiedGrid: step, runs, act, made, madePair, wayRec, pairRec,
 resource, calibration, keptFrag, cap, InClass, tie, a_tie_is_in_the_class_iff); the joint field
 (APFPaper6.TwoWaysGrid: tickFirst, tickSecond, swapJ, madeF, madeFirstF, madeSecondF, madePairF, onlyAtJ, openAt,
 openPairAt, pairOpen, recAt); this packet's thirty-third files (movePlace and its laws; a tick commutes with
 moving; the place a run of moves reaches; the counts step) and thirty-fourth definition file. Basis line: built
 against master 76b2c9b, BASIS 58; bears on row 540 on the tied grid, record 108, G′ and call 7 at the grid; no
 counted end imports it.
status: PROVED for the definitions supplied. Nothing here is an input.
statement: in words.
 1. (moving_a_tied_record_back_undoes_moving, moving_a_tied_state_back_undoes_moving, moved_place_eq_iff) Moving a
    record or a state of the tied grid one place and back undoes it.
 2. (each_ways_tick_commutes_with_moving) Each way's tick commutes with moving the joint field, both ways together.
 3. (a_moved_tied_fragment_acts_on_a_moved_state_as_the_fragment_on_the_state) Every fragment of the tied grid
    (each way's reading and making, the pair's reading and making, each way's tick), moved, acts on a moved state as
    the fragment does on the state.
 4. (moving_a_tied_word_back_undoes_moving, a_moved_tied_word_executes_from_the_moved_state,
    a_moved_tied_word_executes_exactly_when_the_word_does, a_moved_tied_word_keeps_the_records_moved,
    a_moved_tied_word_is_in_the_class_exactly_when_the_word_is) So a moved word executes from a moved state exactly
    when the word does, keeps the records moved, and is in the moved state's budgeted class exactly when the word is
    in the state's.
 5. (moving_the_tied_grid_keeps_one_profile_one) So moving the tied grid one place, both ways together, keeps one
    profile one: row 540's hwell.
 6. (a_run_of_moves_holds_a_tied_joint_at_one_place, a_run_back_to_the_tied_start_object_has_counts_nothing) A run of
    moves holds a joint with both ways at one place, at the start moved by the run's oriented multiplicity; a run
    back to the start's object has counts nothing, since the making of the pair's mark at the start's place tells
    any other place apart.
 7. (the_grids_end_on_the_tied_grid_for_a_tied_joint_held_at_one_place_moved) So by row 540, the B01 objects of the
    tied grid that runs of moves reach from a joint held with both ways at one place, open for the pair's making,
    are the grid of three axes, each with the counts of any run that reaches it.
note: What it shows. Packet 33's result on the one world's own grid, the tied grid where "in step" is said: the
 tied grid is the same at every place when both ways move together, and a tied pair held at one place, moved,
 reaches the grid as B01 objects. Not by this file: moving one way alone (the pair's making reads both ways at one
 place, so it is not expected to keep one profile one; not shown); a joint held at more than one pair of places;
 the order-dependence of what one way's own hops carry, here as in packet 32. No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of
 their clauses, is discharged.
-/
import Definitions.Def_APFSib_ARecordAndAStateOfTheTiedGridMovedOnePlaceBothWaysTogetherAndAFragmentAndAWordMovedWithIt
import Theorems.Thm_APFSib_moving_the_grid_world_one_place_keeps_one_profile_one_so_by_row_540_a_number_held_at_one_place_moved_reaches_the_grid_of_three_axes_as_B01_objects
import Theorems.Thm_APFPaper6_the_tie_as_a_word_its_record_its_bill_and_the_story_of_a_tied_pair

set_option autoImplicit false

namespace APFSib.MobiusOccupant.MovedTiedGrid

open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid APFSib.MobiusOccupant.MovedGrid

/-- 1. Moving a record of the tied grid one place and back undoes it, either way round. -/
theorem moving_a_tied_record_back_undoes_moving (h : Fin 3 × Bool) (r : APFPaper6.TiedGrid.Rc) :
    moveRcT (h.1, !h.2) (moveRcT h r) = r ∧ moveRcT h (moveRcT (h.1, !h.2) r) = r := by
  rcases r with ⟨w, p, k, s⟩ | ⟨p, a, b, u⟩ <;>
    simp [moveRcT, (moving_back_undoes_moving h p).1, (moving_back_undoes_moving h p).2]

/-- 1. Moving a state of the tied grid one place and back undoes it, either way round. -/
theorem moving_a_tied_state_back_undoes_moving (h : Fin 3 × Bool) (x : APFPaper6.TiedGrid.St) :
    moveStT (h.1, !h.2) (moveStT h x) = x ∧ moveStT h (moveStT (h.1, !h.2) x) = x := by
  constructor <;> refine Prod.ext (funext fun r => ?_) (funext fun p => funext fun q => ?_) <;>
    simp [moveStT, moving_a_tied_record_back_undoes_moving, moving_back_undoes_moving]

/-- 2. Each way's tick commutes with moving the joint field, both ways together. -/
theorem each_ways_tick_commutes_with_moving (h : Fin 3 × Bool) (k : Fin 3) (Ψ : JField) :
    tickFirst k (fun p q => Ψ (movePlace h p) (movePlace h q)) =
        (fun p q => tickFirst k Ψ (movePlace h p) (movePlace h q)) ∧
      tickSecond k (fun p q => Ψ (movePlace h p) (movePlace h q)) =
        (fun p q => tickSecond k Ψ (movePlace h p) (movePlace h q)) := by
  constructor
  · funext p q
    simp only [tickFirst]
    rw [congrFun (a_tick_commutes_with_moving h k (fun p' => (swapJ (Ψ p' (movePlace h q))).1)) p,
      congrFun (a_tick_commutes_with_moving h k (fun p' => (swapJ (Ψ p' (movePlace h q))).2)) p]
  · funext p q
    simp only [tickSecond]
    rw [congrFun (a_tick_commutes_with_moving h k (fun q' => (Ψ (movePlace h p) q').1)) q,
      congrFun (a_tick_commutes_with_moving h k (fun q' => (Ψ (movePlace h p) q').2)) q]

/-- 2. A place moved is the place exactly when the place moved back is the other. -/
theorem moved_place_eq_iff (h : Fin 3 × Bool) (p p' : V3) : movePlace h p' = p ↔ p' = movePlace (h.1, !h.2) p := by
  constructor
  · intro e; rw [← e, (moving_back_undoes_moving h p').1]
  · intro e; rw [e, (moving_back_undoes_moving h p).2]

/-- 3. A moved fragment of the tied grid runs from a moved state exactly when the fragment runs from the state, and
leaves the moved state of what it leaves. -/
theorem a_moved_tied_fragment_acts_on_a_moved_state_as_the_fragment_on_the_state (h : Fin 3 × Bool)
    {g g' : APFPaper6.TiedGrid.Ctx} (f : APFPaper6.TiedGrid.Fr g g') (x : APFPaper6.TiedGrid.St) :
    (APFPaper6.TiedGrid.runs (moveFrT h f) (moveStT h x) ↔ APFPaper6.TiedGrid.runs f x) ∧
      APFPaper6.TiedGrid.act (moveFrT h f) (moveStT h x) = moveStT h (APFPaper6.TiedGrid.act f x) := by
  have back := moving_back_undoes_moving h
  have rec_upd : ∀ (r0 : APFPaper6.TiedGrid.Rc), (fun r => Function.update (fun r' => x.1 (moveRcT (h.1, !h.2) r'))
      (moveRcT h r0) true r) = fun r => Function.update x.1 r0 true (moveRcT (h.1, !h.2) r) := by
    intro r0
    funext r
    simp only [Function.update_apply]
    by_cases e : r = moveRcT h r0
    · rw [if_pos e, if_pos]; rw [e, (moving_a_tied_record_back_undoes_moving h r0).1]
    · rw [if_neg e, if_neg]
      intro e'; apply e; rw [← e', (moving_a_tied_record_back_undoes_moving h r).2]
  cases f with
  | rd w p s =>
    refine ⟨?_, rfl⟩
    show (moveStT h x).1 (APFPaper6.TiedGrid.wayRec w g (movePlace h p) s) = true ↔
      x.1 (APFPaper6.TiedGrid.wayRec w g p s) = true
    simp [moveStT, moveRcT, APFPaper6.TiedGrid.wayRec, recAt, (back p).1]
  | rdPair p u =>
    refine ⟨?_, rfl⟩
    show (moveStT h x).1 (APFPaper6.TiedGrid.pairRec g (movePlace h p) u) = true ↔
      x.1 (APFPaper6.TiedGrid.pairRec g p u) = true
    simp [moveStT, moveRcT, APFPaper6.TiedGrid.pairRec, (back p).1]
  | mk w p s =>
    constructor
    · show openAt w (movePlace h p) s (moveStT h x).2 ↔ openAt w p s x.2
      cases w
      · show (∃ p', APFPaper6.TwoWays.secondOpen s ((moveStT h x).2 p' (movePlace h p))) ↔
          ∃ p', APFPaper6.TwoWays.secondOpen s (x.2 p' p)
        simp only [moveStT, (back p).1]
        constructor
        · rintro ⟨p', hp⟩; exact ⟨_, hp⟩
        · rintro ⟨p', hp⟩; exact ⟨movePlace h p', by rw [(back p').1]; exact hp⟩
      · show (∃ q, APFPaper6.TwoWays.firstOpen s ((moveStT h x).2 (movePlace h p) q)) ↔
          ∃ q, APFPaper6.TwoWays.firstOpen s (x.2 p q)
        simp only [moveStT, (back p).1]
        constructor
        · rintro ⟨q, hq⟩; exact ⟨_, hq⟩
        · rintro ⟨q, hq⟩; exact ⟨movePlace h q, by rw [(back q).1]; exact hq⟩
    · show APFPaper6.TiedGrid.made g w (movePlace h p) s (moveStT h x) = moveStT h (APFPaper6.TiedGrid.made g w p s x)
      refine Prod.ext ?_ (funext fun a => funext fun b => ?_)
      · have : APFPaper6.TiedGrid.wayRec w g (movePlace h p) s = moveRcT h (APFPaper6.TiedGrid.wayRec w g p s) := rfl
        simp only [APFPaper6.TiedGrid.made, moveStT, this]
        exact rec_upd _
      · cases w
        · simp only [APFPaper6.TiedGrid.made, moveStT, madeF, madeSecondF]
          by_cases e : b = movePlace h p
          · rw [if_pos e, if_pos ((moved_place_eq_iff (h.1, !h.2) p b).2 (by simpa using e))]
            rw [(back p).1]
          · rw [if_neg e, if_neg]
            intro e'; apply e; rw [← e', (back b).2]
        · simp only [APFPaper6.TiedGrid.made, moveStT, madeF, madeFirstF]
          by_cases e : a = movePlace h p
          · rw [if_pos e, if_pos ((moved_place_eq_iff (h.1, !h.2) p a).2 (by simpa using e))]
            rw [(back p).1]
          · rw [if_neg e, if_neg]
            intro e'; apply e; rw [← e', (back a).2]
  | mkPair p u =>
    constructor
    · show openPairAt (movePlace h p) u (moveStT h x).2 ↔ openPairAt p u x.2
      simp only [openPairAt, moveStT, (back p).1]
    · show APFPaper6.TiedGrid.madePair g (movePlace h p) u (moveStT h x) =
        moveStT h (APFPaper6.TiedGrid.madePair g p u x)
      refine Prod.ext ?_ (funext fun a => funext fun b => ?_)
      · have : APFPaper6.TiedGrid.pairRec g (movePlace h p) u = moveRcT h (APFPaper6.TiedGrid.pairRec g p u) := rfl
        simp only [APFPaper6.TiedGrid.madePair, moveStT, this]
        exact rec_upd _
      · simp only [APFPaper6.TiedGrid.madePair, moveStT, madePairF, onlyAtJ, (back p).1]
        by_cases e : a = movePlace h p ∧ b = movePlace h p
        · rw [if_pos e, if_pos ⟨by rw [e.1, (back p).1], by rw [e.2, (back p).1]⟩]
        · rw [if_neg e, if_neg]
          rintro ⟨e1, e2⟩; apply e
          exact ⟨by rw [← e1, (back a).2], by rw [← e2, (back b).2]⟩
  | tick1 =>
    refine ⟨Iff.rfl, Prod.ext rfl ?_⟩
    exact (each_ways_tick_commutes_with_moving (h.1, !h.2) (g.1 + 1) x.2).1
  | tick2 =>
    refine ⟨Iff.rfl, Prod.ext rfl ?_⟩
    exact (each_ways_tick_commutes_with_moving (h.1, !h.2) (g.2 + 1) x.2).2

/-- 4. Moving a word of the tied grid one place and back leaves it as it was. -/
theorem moving_a_tied_word_back_undoes_moving (h : Fin 3 × Bool) {g g' : APFPaper6.TiedGrid.Ctx}
    (w : Word APFPaper6.TiedGrid.Fr g g') : moveWordT (h.1, !h.2) (moveWordT h w) = w := by
  induction w with
  | nil g => rfl
  | cons f w ih =>
    show Word.cons (moveFrT (h.1, !h.2) (moveFrT h f)) (moveWordT (h.1, !h.2) (moveWordT h w)) = _
    rw [ih]
    congr 1
    cases f <;> simp [moveFrT, moving_back_undoes_moving]

/-- 4. A moved word of the tied grid executes from a moved state to the moved end. -/
theorem a_moved_tied_word_executes_from_the_moved_state (h : Fin 3 × Bool) {g g' : APFPaper6.TiedGrid.Ctx}
    (w : Word APFPaper6.TiedGrid.Fr g g') (x z : APFPaper6.TiedGrid.St) :
    Executes APFPaper6.TiedGrid.step w x z →
      Executes APFPaper6.TiedGrid.step (moveWordT h w) (moveStT h x) (moveStT h z) := by
  induction w generalizing x with
  | nil g =>
    intro e
    show moveStT h x = moveStT h z
    rw [show x = z from e]
  | cons f w ih =>
    rintro ⟨y, ⟨hr, hy⟩, hw⟩
    refine ⟨moveStT h y, ⟨(a_moved_tied_fragment_acts_on_a_moved_state_as_the_fragment_on_the_state h f x).1.2 hr, ?_⟩,
      ih y hw⟩
    rw [hy, (a_moved_tied_fragment_acts_on_a_moved_state_as_the_fragment_on_the_state h f x).2]

/-- 4. So a moved word of the tied grid executes from a moved state exactly when the word executes from the state. -/
theorem a_moved_tied_word_executes_exactly_when_the_word_does (h : Fin 3 × Bool) {g g' : APFPaper6.TiedGrid.Ctx}
    (w : Word APFPaper6.TiedGrid.Fr g g') (x : APFPaper6.TiedGrid.St) :
    (∃ z, Executes APFPaper6.TiedGrid.step (moveWordT h w) (moveStT h x) z) ↔
      (∃ z, Executes APFPaper6.TiedGrid.step w x z) := by
  constructor
  · rintro ⟨z, hz⟩
    have := a_moved_tied_word_executes_from_the_moved_state (h.1, !h.2) _ _ _ hz
    rw [moving_a_tied_word_back_undoes_moving, (moving_a_tied_state_back_undoes_moving h x).1] at this
    exact ⟨_, this⟩
  · rintro ⟨z, hz⟩
    exact ⟨_, a_moved_tied_word_executes_from_the_moved_state h w x z hz⟩

/-- 5. A moved word of the tied grid keeps the records the word keeps, moved. -/
theorem a_moved_tied_word_keeps_the_records_moved (h : Fin 3 × Bool) (g : APFPaper6.TiedGrid.Ctx)
    {g1 g2 : APFPaper6.TiedGrid.Ctx} (w : Word APFPaper6.TiedGrid.Fr g1 g2) :
    keptByFragments (Rec := fun _ => APFPaper6.TiedGrid.Rc) APFPaper6.TiedGrid.keptFrag g (moveWordT h w) =
      (keptByFragments (Rec := fun _ => APFPaper6.TiedGrid.Rc) APFPaper6.TiedGrid.keptFrag g w).image (moveRcT h) := by
  induction w with
  | nil g => rfl
  | cons f w ih =>
    show APFPaper6.TiedGrid.keptFrag g _ _ (moveFrT h f) ∪
        keptByFragments (Rec := fun _ => APFPaper6.TiedGrid.Rc) APFPaper6.TiedGrid.keptFrag g (moveWordT h w) =
      (APFPaper6.TiedGrid.keptFrag g _ _ f ∪
        keptByFragments (Rec := fun _ => APFPaper6.TiedGrid.Rc) APFPaper6.TiedGrid.keptFrag g w).image (moveRcT h)
    rw [ih, Finset.image_union]
    congr 1
    cases f <;> rfl

/-- 6. A moved word of the tied grid is in the budgeted class of a moved state exactly when the word is in the class of
the state. -/
theorem a_moved_tied_word_is_in_the_class_exactly_when_the_word_is (Cg : APFPaper6.TiedGrid.Ctx → NNReal)
    (h : Fin 3 × Bool) (g : APFPaper6.TiedGrid.Ctx) (x : APFPaper6.TiedGrid.St) (w : WordFrom APFPaper6.TiedGrid.Fr g) :
    Cont APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource APFPaper6.TiedGrid.calibration Cg g (moveStT h x)
        (moveWordFromT h w) ↔
      Cont APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource APFPaper6.TiedGrid.calibration Cg g x w := by
  have hc : APFPaper6.TiedGrid.calibration g (APFPaper6.TiedGrid.resource g (moveWordFromT h w)) =
      APFPaper6.TiedGrid.calibration g (APFPaper6.TiedGrid.resource g w) := by
    show (((keptByFragments (Rec := fun _ => APFPaper6.TiedGrid.Rc) APFPaper6.TiedGrid.keptFrag g (moveWordT h w.2)).card : ℕ) :
        NNReal) =
      (((keptByFragments (Rec := fun _ => APFPaper6.TiedGrid.Rc) APFPaper6.TiedGrid.keptFrag g w.2).card : ℕ) : NNReal)
    rw [a_moved_tied_word_keeps_the_records_moved, Finset.card_image_of_injective]
    intro r r' e
    have := congrArg (moveRcT (h.1, !h.2)) e
    rwa [(moving_a_tied_record_back_undoes_moving h r).1, (moving_a_tied_record_back_undoes_moving h r').1] at this
  show ((∃ y, Executes APFPaper6.TiedGrid.step (moveWordT h w.2) (moveStT h x) y) ∧
      APFPaper6.TiedGrid.calibration g (APFPaper6.TiedGrid.resource g (moveWordFromT h w)) ≤ Cg g) ↔
    ((∃ y, Executes APFPaper6.TiedGrid.step w.2 x y) ∧
      APFPaper6.TiedGrid.calibration g (APFPaper6.TiedGrid.resource g w) ≤ Cg g)
  rw [a_moved_tied_word_executes_exactly_when_the_word_does, hc]

/-- 6. **Moving the tied grid one place, both ways together, keeps one profile one.** -/
theorem moving_the_tied_grid_keeps_one_profile_one (Cg : APFPaper6.TiedGrid.Ctx → NNReal) (h : Fin 3 × Bool)
    (g : APFPaper6.TiedGrid.Ctx) (x y : APFPaper6.TiedGrid.St)
    (e : Cont APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource APFPaper6.TiedGrid.calibration Cg g x =
      Cont APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource APFPaper6.TiedGrid.calibration Cg g y) :
    Cont APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource APFPaper6.TiedGrid.calibration Cg g (moveStT h x) =
      Cont APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource APFPaper6.TiedGrid.calibration Cg g (moveStT h y) := by
  funext w
  have hw : moveWordFromT h (moveWordFromT (h.1, !h.2) w) = w := by
    obtain ⟨g', w'⟩ := w
    have := moving_a_tied_word_back_undoes_moving (h.1, !h.2) w'
    simp only [Bool.not_not] at this
    show (⟨g', moveWordT h (moveWordT (h.1, !h.2) w')⟩ : WordFrom APFPaper6.TiedGrid.Fr g) = ⟨g', w'⟩
    rw [this]
  rw [← hw, propext (a_moved_tied_word_is_in_the_class_exactly_when_the_word_is Cg h g x _),
    propext (a_moved_tied_word_is_in_the_class_exactly_when_the_word_is Cg h g y _), e]

/-- 7. A run of moves of a joint held with both ways at one place, every record unmade, holds it with both ways at one
place. -/
theorem a_run_of_moves_holds_a_tied_joint_at_one_place (c : V3) (J : APFPaper6.TwoWays.Joint2)
    (w : List (Fin 3 × Bool)) :
    w.foldr moveStT ((fun _ => false), onlyAtJ c c J) =
      ((fun _ => false), onlyAtJ (w.foldr movePlace c) (w.foldr movePlace c) J) := by
  induction w with
  | nil => rfl
  | cons h w ih =>
    rw [List.foldr_cons, ih, List.foldr_cons]
    refine Prod.ext rfl (funext fun a => funext fun b => ?_)
    simp only [moveStT, onlyAtJ]
    have ea := moved_place_eq_iff (h.1, !h.2) (w.foldr movePlace c) a
    have eb := moved_place_eq_iff (h.1, !h.2) (w.foldr movePlace c) b
    simp only [Bool.not_not, Prod.mk.eta] at ea eb
    by_cases hab : a = movePlace h (w.foldr movePlace c) ∧ b = movePlace h (w.foldr movePlace c)
    · rw [if_pos hab, if_pos ⟨ea.2 hab.1, eb.2 hab.2⟩]
    · rw [if_neg hab, if_neg]
      rintro ⟨h1, h2⟩
      exact hab ⟨ea.1 h1, eb.1 h2⟩

/-- 8. **Record 108's condition, for a tied joint held at one place.** If a run of moves leaves a state that is one
B01 object with the start, its counts are nothing: the making of the pair's mark at the start's place, on an open
side, tells any other place apart. -/
theorem a_run_back_to_the_tied_start_object_has_counts_nothing (C : NNReal) (hC : 1 ≤ C) (g : APFPaper6.TiedGrid.Ctx)
    (c : V3) (J : APFPaper6.TwoWays.Joint2) (u : Bool) (hJ : pairOpen u J) (w : List (Fin 3 × Bool))
    (e : APFB01.physicalClass (Cont APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource APFPaper6.TiedGrid.calibration
        (APFPaper6.TiedGrid.cap C) g) (w.foldr moveStT ((fun _ => false), onlyAtJ c c J)) =
      APFB01.physicalClass (Cont APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource APFPaper6.TiedGrid.calibration
        (APFPaper6.TiedGrid.cap C) g) ((fun _ => false), onlyAtJ c c J)) :
    (fun k => APFOriented.omult APFOriented.hopBack (APFOriented.runDrawing w) (k, true)) = 0 := by
  have hr := (Equivalence.eqvGen_iff
    (r := fun a b : APFPaper6.TiedGrid.St =>
      Cont APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource APFPaper6.TiedGrid.calibration (APFPaper6.TiedGrid.cap C) g a =
      Cont APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource APFPaper6.TiedGrid.calibration (APFPaper6.TiedGrid.cap C) g b)
    ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩).1 (Quot.eqvGen_exact e)
  have hw := congrFun hr (APFPaper6.TiedGrid.tie g c u)
  have yes : APFPaper6.TiedGrid.InClass C g ((fun _ => false), onlyAtJ c c J) (APFPaper6.TiedGrid.tie g c u) := by
    rw [APFPaper6.TiedGrid.a_tie_is_in_the_class_iff]
    refine ⟨?_, hC⟩
    show pairOpen u (onlyAtJ c c J c c)
    simp only [onlyAtJ, and_self, if_true]
    exact hJ
  have yes' : APFPaper6.TiedGrid.InClass C g (w.foldr moveStT ((fun _ => false), onlyAtJ c c J))
      (APFPaper6.TiedGrid.tie g c u) := by
    show Cont APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource APFPaper6.TiedGrid.calibration (APFPaper6.TiedGrid.cap C) g _ _
    rw [hw]; exact yes
  rw [a_run_of_moves_holds_a_tied_joint_at_one_place, APFPaper6.TiedGrid.a_tie_is_in_the_class_iff] at yes'
  obtain ⟨ho, -⟩ := yes'
  have hp : w.foldr movePlace c = c := by
    by_contra hne
    change pairOpen u (onlyAtJ (w.foldr movePlace c) (w.foldr movePlace c) J c c) at ho
    simp only [onlyAtJ, Ne.symm hne, false_and, if_false] at ho
    apply ho
    cases u <;> rfl
  rw [the_place_a_run_of_moves_reaches] at hp
  obtain ⟨cx, cy, cz⟩ := c
  simp only [V3.mk.injEq, add_eq_left] at hp
  obtain ⟨h0, h1, h2⟩ := hp
  funext k
  fin_cases k
  exacts [h0, h1, h2]

/-- 9. **The grid's end on the tied grid, its places a tied joint held at one place, moved with both ways.** By row
540, the B01 objects of the tied grid that runs of moves reach from a joint held with both ways at one place, open
for the making of the pair's mark, every record unmade, are the grid of three axes, each with the counts of any run
that reaches it. -/
theorem the_grids_end_on_the_tied_grid_for_a_tied_joint_held_at_one_place_moved (C : NNReal) (hC : 1 ≤ C)
    (g : APFPaper6.TiedGrid.Ctx) (c : V3) (J : APFPaper6.TwoWays.Joint2) (u : Bool) (hJ : pairOpen u J) :
    ∃ e : {p : APFOccupant.OnTheOriginal.Obj APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource
          APFPaper6.TiedGrid.calibration (APFPaper6.TiedGrid.cap C) g //
        ∃ w, APFB01.physicalClass (Cont APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource
          APFPaper6.TiedGrid.calibration (APFPaper6.TiedGrid.cap C) g)
          (w.foldr moveStT ((fun _ => false), onlyAtJ c c J)) = p} ≃ (Fin 3 → ℤ),
      ∀ w, e ⟨APFB01.physicalClass (Cont APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource
          APFPaper6.TiedGrid.calibration (APFPaper6.TiedGrid.cap C) g)
          (w.foldr moveStT ((fun _ => false), onlyAtJ c c J)), w, rfl⟩ =
        fun k => APFOriented.omult APFOriented.hopBack (APFOriented.runDrawing w) (k, true) := by
  apply APFOccupant.OnTheOriginal.the_grids_end_on_the_original_occupant APFPaper6.TiedGrid.step
    APFPaper6.TiedGrid.resource APFPaper6.TiedGrid.calibration (APFPaper6.TiedGrid.cap C) g moveStT
    ((fun _ => false), onlyAtJ c c J) (fun h x y e => moving_the_tied_grid_keeps_one_profile_one _ h g x y e)
    (fun w k => APFOriented.omult APFOriented.hopBack (APFOriented.runDrawing w) (k, true))
  · funext k; simp [APFOriented.omult, APFOriented.runDrawing]
  · exact the_counts_of_a_run_of_moves_step
  · intro w w' e v _
    have hpos : w.foldr movePlace c = w'.foldr movePlace c := by
      rw [the_place_a_run_of_moves_reaches, the_place_a_run_of_moves_reaches, e]
    rw [a_run_of_moves_holds_a_tied_joint_at_one_place, a_run_of_moves_holds_a_tied_joint_at_one_place, hpos]
  · exact a_run_back_to_the_tied_start_object_has_counts_nothing C hC g c J u hJ

end APFSib.MobiusOccupant.MovedTiedGrid
