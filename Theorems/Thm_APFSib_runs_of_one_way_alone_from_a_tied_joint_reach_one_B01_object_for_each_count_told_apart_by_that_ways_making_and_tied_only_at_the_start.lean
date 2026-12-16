/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-15; not gated, not reviewed)
name: APFSib_runs_of_one_way_alone_from_a_tied_joint_reach_one_B01_object_for_each_count_told_apart_by_that_ways_making_and_tied_only_at_the_start
title: Runs of one way alone from a tied joint reach one B01 object for each count, told apart by that way's
 making, and tied only at the start
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-15 07:50 Pacific: "Start with one and get as far as you can on all open items",
 item three of Sib's list of 07:46 (M6b): what runs of one way alone reach on the tied grid, left open by row 1558.
status: PROVED (standard axioms).
statement: in words. On the tied grid, a joint held at one pair of places, every record unmade.
 1. Moving the first way alone carries a joint held at a pair of places to the pair with the first place moved; the
    same for the second way and the second place.
 2. A run of first-way moves alone from a joint tied at a place holds the joint at the start moved by the run (the
    first way) and the start (the second way); the same for the second way.
 3. Two such runs of one oriented multiplicity leave one state.
 4. The pair's making is open somewhere after such a run exactly when the run's count is nought: only the start is
    tied.
 5. Where the first way of the joint is open on a side, two such runs reach one B01 object exactly when they have
    one oriented multiplicity. So the B01 objects runs of the first way alone reach are one for each count, the
    grid of three axes, told apart by the first way's making.
 6. The same for the second way alone.
note: What it shows. Runs of one way alone reach a grid of three axes, as runs of both ways together do (row 1555),
 but every object of it except the start is untied. So a tied pair is in step only where it started; a way moved
 alone does not carry the tie. This is shown directly, without row 540's well-definedness for one-way moves.
 Not shown: whether moving one way alone keeps one profile one (row 540's hwell for such moves) on states other
 than these; the method of row 1555 does not carry over, since a one-way move takes the pair's making at a place to
 a reading of the joint at two different places, which is no fragment of the world. Research packet, Closet; not a
 count change. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_moving_one_way_of_a_tied_joint_alone_unties_it_the_pairs_making_is_open_nowhere_and_the_state_is_in_no_B01_object_of_the_grid_both_ways_together_reach
import Theorems.Thm_APFSib_on_runs_a_run_after_a_run_is_a_run_so_the_sentence_at_runs_gives_D_OM_on_runs_and_D_OM_on_runs_is_exactly_hops_commuting_and_the_hop_back_undoing_the_hop

set_option autoImplicit false

namespace APFSib.MobiusOccupant.OneWayRuns

open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid APFSib.MobiusOccupant.MovedGrid
  APFSib.MobiusOccupant.MovedTiedGrid APFSib.MobiusOccupant.OneWayMoved APFPaper6.MarkGrid

/-- **1.** Moving the first way alone carries a joint held at a pair of places to the pair with the first place
moved. -/
theorem a_joint_with_the_first_way_moved_alone (h : Fin 3 × Bool) (c d : V3) (J : APFPaper6.TwoWays.Joint2) :
    moveStOne true h ((fun _ => false), onlyAtJ c d J) = ((fun _ => false), onlyAtJ (movePlace h c) d J) := by
  refine Prod.ext rfl (funext fun a => funext fun b => ?_)
  show onlyAtJ c d J (movePlace (h.1, !h.2) a) b = onlyAtJ (movePlace h c) d J a b
  have ea := moved_place_eq_iff (h.1, !h.2) c a
  simp only [Bool.not_not, Prod.mk.eta] at ea
  simp only [onlyAtJ]
  by_cases hab : a = movePlace h c ∧ b = d
  · rw [if_pos hab, if_pos ⟨ea.2 hab.1, hab.2⟩]
  · rw [if_neg hab, if_neg]
    rintro ⟨h1, h2⟩
    exact hab ⟨ea.1 h1, h2⟩

/-- **1.** The same for the second way and the second place. -/
theorem a_joint_with_the_second_way_moved_alone (h : Fin 3 × Bool) (c d : V3) (J : APFPaper6.TwoWays.Joint2) :
    moveStOne false h ((fun _ => false), onlyAtJ c d J) = ((fun _ => false), onlyAtJ c (movePlace h d) J) := by
  refine Prod.ext rfl (funext fun a => funext fun b => ?_)
  show onlyAtJ c d J a (movePlace (h.1, !h.2) b) = onlyAtJ c (movePlace h d) J a b
  have eb := moved_place_eq_iff (h.1, !h.2) d b
  simp only [Bool.not_not, Prod.mk.eta] at eb
  simp only [onlyAtJ]
  by_cases hab : a = c ∧ b = movePlace h d
  · rw [if_pos hab, if_pos ⟨hab.1, eb.2 hab.2⟩]
  · rw [if_neg hab, if_neg]
    rintro ⟨h1, h2⟩
    exact hab ⟨h1, eb.1 h2⟩

/-- **2.** A run of first-way moves alone from a joint tied at a place. -/
theorem a_run_of_the_first_way_alone_from_a_tied_joint (c : V3) (J : APFPaper6.TwoWays.Joint2)
    (w : List (Fin 3 × Bool)) :
    w.foldr (moveStOne true) ((fun _ => false), onlyAtJ c c J) =
      ((fun _ => false), onlyAtJ (w.foldr movePlace c) c J) := by
  induction w with
  | nil => rfl
  | cons h w ih =>
    rw [List.foldr_cons, ih, a_joint_with_the_first_way_moved_alone]
    rfl

/-- **2.** A run of second-way moves alone from a joint tied at a place. -/
theorem a_run_of_the_second_way_alone_from_a_tied_joint (c : V3) (J : APFPaper6.TwoWays.Joint2)
    (w : List (Fin 3 × Bool)) :
    w.foldr (moveStOne false) ((fun _ => false), onlyAtJ c c J) =
      ((fun _ => false), onlyAtJ c (w.foldr movePlace c) J) := by
  induction w with
  | nil => rfl
  | cons h w ih =>
    rw [List.foldr_cons, ih, a_joint_with_the_second_way_moved_alone]
    rfl

/-- The place a run reaches is the start plus the run's count, so runs of one oriented multiplicity reach one
place. -/
theorem runs_of_one_oriented_multiplicity_reach_one_place (c : V3) (w w' : List (Fin 3 × Bool))
    (e : APFOriented.omult APFOriented.hopBack (APFOriented.runDrawing w) =
      APFOriented.omult APFOriented.hopBack (APFOriented.runDrawing w')) :
    w.foldr movePlace c = w'.foldr movePlace c := by
  rw [the_place_a_run_of_moves_reaches, the_place_a_run_of_moves_reaches, e]

/-- Runs that reach one place have one oriented multiplicity. -/
theorem runs_that_reach_one_place_have_one_oriented_multiplicity (c : V3) (w w' : List (Fin 3 × Bool))
    (e : w.foldr movePlace c = w'.foldr movePlace c) :
    APFOriented.omult APFOriented.hopBack (APFOriented.runDrawing w) =
      APFOriented.omult APFOriented.hopBack (APFOriented.runDrawing w') := by
  rw [the_place_a_run_of_moves_reaches, the_place_a_run_of_moves_reaches, V3.ext_iff] at e
  simp only [add_right_inj] at e
  obtain ⟨e0, e1, e2⟩ := e
  apply (APFSib.MobiusOccupant.GridRuns.one_oriented_multiplicity_exactly_when_one_forward_count w w').2
  funext k
  fin_cases k
  · exact e0
  · exact e1
  · exact e2

/-- **3.** Two runs of the first way alone of one oriented multiplicity leave one state; the same for the
second. -/
theorem runs_of_one_way_alone_of_one_oriented_multiplicity_leave_one_state (c : V3)
    (J : APFPaper6.TwoWays.Joint2) (w w' : List (Fin 3 × Bool))
    (e : APFOriented.omult APFOriented.hopBack (APFOriented.runDrawing w) =
      APFOriented.omult APFOriented.hopBack (APFOriented.runDrawing w')) :
    w.foldr (moveStOne true) ((fun _ => false), onlyAtJ c c J) =
        w'.foldr (moveStOne true) ((fun _ => false), onlyAtJ c c J) ∧
      w.foldr (moveStOne false) ((fun _ => false), onlyAtJ c c J) =
        w'.foldr (moveStOne false) ((fun _ => false), onlyAtJ c c J) := by
  rw [a_run_of_the_first_way_alone_from_a_tied_joint, a_run_of_the_first_way_alone_from_a_tied_joint,
    a_run_of_the_second_way_alone_from_a_tied_joint, a_run_of_the_second_way_alone_from_a_tied_joint,
    runs_of_one_oriented_multiplicity_reach_one_place c w w' e]
  exact ⟨rfl, rfl⟩

/-- **4.** After a run of the first way alone from a joint tied at a place, open for the pair's making on a side,
the pair's making is open somewhere exactly when the run's count is nought: only the start is tied. -/
theorem after_a_run_of_one_way_alone_only_the_start_is_tied (c : V3) (J : APFPaper6.TwoWays.Joint2) (u : Bool)
    (hJ : pairOpen u J) (w : List (Fin 3 × Bool)) :
    ((∃ p, openPairAt p u (w.foldr (moveStOne true) ((fun _ => false), onlyAtJ c c J)).2) ↔
        APFOriented.omult APFOriented.hopBack (APFOriented.runDrawing w) = 0) ∧
      ((∃ p, openPairAt p u (w.foldr (moveStOne false) ((fun _ => false), onlyAtJ c c J)).2) ↔
        APFOriented.omult APFOriented.hopBack (APFOriented.runDrawing w) = 0) := by
  have hnil : APFOriented.omult APFOriented.hopBack (APFOriented.runDrawing ([] : List (Fin 3 × Bool))) = 0 := by
    funext x
    simp [APFOriented.omult, APFOriented.runDrawing]
  have key : w.foldr movePlace c = c ↔ APFOriented.omult APFOriented.hopBack (APFOriented.runDrawing w) = 0 := by
    constructor
    · intro e
      rw [← hnil]
      exact runs_that_reach_one_place_have_one_oriented_multiplicity c w [] e
    · intro e
      rw [← hnil] at e
      exact runs_of_one_oriented_multiplicity_reach_one_place c w [] e
  have tiedAtStart : ∃ p, openPairAt p u (onlyAtJ c c J) := by
    refine ⟨c, ?_⟩
    change pairOpen u (onlyAtJ c c J c c)
    simp only [onlyAtJ, and_self, if_true]
    exact hJ
  rw [a_run_of_the_first_way_alone_from_a_tied_joint, a_run_of_the_second_way_alone_from_a_tied_joint]
  constructor
  · constructor
    · rintro ⟨p, hp⟩
      by_contra hne
      exact with_one_way_moved_alone_the_pairs_making_is_open_nowhere _ _ (fun e => hne (key.1 e)) J p u hp
    · intro e
      rw [key.2 e]
      exact tiedAtStart
  · constructor
    · rintro ⟨p, hp⟩
      by_contra hne
      exact with_one_way_moved_alone_the_pairs_making_is_open_nowhere _ _ (fun e => hne (key.1 e.symm)) J p u hp
    · intro e
      rw [key.2 e]
      exact tiedAtStart

/-- One profile gives one answer to every word. -/
theorem one_object_one_answer (C : NNReal) (g : APFPaper6.TiedGrid.Ctx) (x y : APFPaper6.TiedGrid.St)
    (e : APFB01.physicalClass (Cont APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource APFPaper6.TiedGrid.calibration
        (APFPaper6.TiedGrid.cap C) g) x =
      APFB01.physicalClass (Cont APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource APFPaper6.TiedGrid.calibration
        (APFPaper6.TiedGrid.cap C) g) y) :
    Cont APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource APFPaper6.TiedGrid.calibration
        (APFPaper6.TiedGrid.cap C) g x =
      Cont APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource APFPaper6.TiedGrid.calibration
        (APFPaper6.TiedGrid.cap C) g y :=
  (Equivalence.eqvGen_iff
    (r := fun a b : APFPaper6.TiedGrid.St =>
      Cont APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource APFPaper6.TiedGrid.calibration (APFPaper6.TiedGrid.cap C) g a =
      Cont APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource APFPaper6.TiedGrid.calibration (APFPaper6.TiedGrid.cap C) g b)
    ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩).1 (Quot.eqvGen_exact e)

/-- **5.** Where the first way of the joint is open on a side, two runs of the first way alone reach one B01 object
exactly when they have one oriented multiplicity. -/
theorem runs_of_the_first_way_alone_reach_one_object_exactly_for_one_count (C : NNReal) (hC : 1 ≤ C)
    (g : APFPaper6.TiedGrid.Ctx) (c : V3) (J : APFPaper6.TwoWays.Joint2) (s : Bool)
    (hJ : APFPaper6.TwoWays.firstOpen s J) (w w' : List (Fin 3 × Bool)) :
    APFB01.physicalClass (Cont APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource APFPaper6.TiedGrid.calibration
        (APFPaper6.TiedGrid.cap C) g) (w.foldr (moveStOne true) ((fun _ => false), onlyAtJ c c J)) =
      APFB01.physicalClass (Cont APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource APFPaper6.TiedGrid.calibration
        (APFPaper6.TiedGrid.cap C) g) (w'.foldr (moveStOne true) ((fun _ => false), onlyAtJ c c J)) ↔
    APFOriented.omult APFOriented.hopBack (APFOriented.runDrawing w) =
      APFOriented.omult APFOriented.hopBack (APFOriented.runDrawing w') := by
  constructor
  · intro e
    have hr := one_object_one_answer C g _ _ e
    rw [a_run_of_the_first_way_alone_from_a_tied_joint, a_run_of_the_first_way_alone_from_a_tied_joint] at hr
    have hw := congrFun hr (APFPaper6.TiedGrid.gain g true (w.foldr movePlace c) s)
    have yes : APFPaper6.TiedGrid.InClass C g ((fun _ => false), onlyAtJ (w.foldr movePlace c) c J)
        (APFPaper6.TiedGrid.gain g true (w.foldr movePlace c) s) := by
      rw [APFPaper6.TiedGrid.a_gain_is_in_the_class_iff]
      refine ⟨⟨c, ?_⟩, hC⟩
      simp only [onlyAtJ, and_self, if_true]
      exact hJ
    have yes' : APFPaper6.TiedGrid.InClass C g ((fun _ => false), onlyAtJ (w'.foldr movePlace c) c J)
        (APFPaper6.TiedGrid.gain g true (w.foldr movePlace c) s) := by
      show Cont APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource APFPaper6.TiedGrid.calibration
        (APFPaper6.TiedGrid.cap C) g _ _
      rw [← hw]
      exact yes
    rw [APFPaper6.TiedGrid.a_gain_is_in_the_class_iff] at yes'
    obtain ⟨⟨q, hq⟩, -⟩ := yes'
    apply runs_that_reach_one_place_have_one_oriented_multiplicity c w w'
    by_contra hne
    have hnot : ¬ (w.foldr movePlace c = w'.foldr movePlace c ∧ q = c) := fun h => hne h.1
    simp only [onlyAtJ, if_neg hnot] at hq
    cases s <;> exact hq rfl
  · intro e
    rw [(runs_of_one_way_alone_of_one_oriented_multiplicity_leave_one_state c J w w' e).1]

/-- **6.** The same for the second way alone, told apart by the second way's making. -/
theorem runs_of_the_second_way_alone_reach_one_object_exactly_for_one_count (C : NNReal) (hC : 1 ≤ C)
    (g : APFPaper6.TiedGrid.Ctx) (c : V3) (J : APFPaper6.TwoWays.Joint2) (s : Bool)
    (hJ : APFPaper6.TwoWays.secondOpen s J) (w w' : List (Fin 3 × Bool)) :
    APFB01.physicalClass (Cont APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource APFPaper6.TiedGrid.calibration
        (APFPaper6.TiedGrid.cap C) g) (w.foldr (moveStOne false) ((fun _ => false), onlyAtJ c c J)) =
      APFB01.physicalClass (Cont APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource APFPaper6.TiedGrid.calibration
        (APFPaper6.TiedGrid.cap C) g) (w'.foldr (moveStOne false) ((fun _ => false), onlyAtJ c c J)) ↔
    APFOriented.omult APFOriented.hopBack (APFOriented.runDrawing w) =
      APFOriented.omult APFOriented.hopBack (APFOriented.runDrawing w') := by
  constructor
  · intro e
    have hr := one_object_one_answer C g _ _ e
    rw [a_run_of_the_second_way_alone_from_a_tied_joint, a_run_of_the_second_way_alone_from_a_tied_joint] at hr
    have hw := congrFun hr (APFPaper6.TiedGrid.gain g false (w.foldr movePlace c) s)
    have yes : APFPaper6.TiedGrid.InClass C g ((fun _ => false), onlyAtJ c (w.foldr movePlace c) J)
        (APFPaper6.TiedGrid.gain g false (w.foldr movePlace c) s) := by
      rw [APFPaper6.TiedGrid.a_gain_is_in_the_class_iff]
      refine ⟨⟨c, ?_⟩, hC⟩
      simp only [onlyAtJ, and_self, if_true]
      exact hJ
    have yes' : APFPaper6.TiedGrid.InClass C g ((fun _ => false), onlyAtJ c (w'.foldr movePlace c) J)
        (APFPaper6.TiedGrid.gain g false (w.foldr movePlace c) s) := by
      show Cont APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource APFPaper6.TiedGrid.calibration
        (APFPaper6.TiedGrid.cap C) g _ _
      rw [← hw]
      exact yes
    rw [APFPaper6.TiedGrid.a_gain_is_in_the_class_iff] at yes'
    obtain ⟨⟨p, hp⟩, -⟩ := yes'
    apply runs_that_reach_one_place_have_one_oriented_multiplicity c w w'
    by_contra hne
    have hnot : ¬ (p = c ∧ w.foldr movePlace c = w'.foldr movePlace c) := fun h => hne h.2
    simp only [onlyAtJ, if_neg hnot] at hp
    cases s <;> simp [APFPaper6.TwoWays.secondOpen, APFPaper6.MarkWorld.SideOpen, zeroJ] at hp
  · intro e
    rw [(runs_of_one_way_alone_of_one_oriented_multiplicity_leave_one_state c J w w' e).2]

end APFSib.MobiusOccupant.OneWayRuns
