/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-14, pass 738; research, record 196)
name: APFOne_moving_the_world_is_no_word_from_the_occupant_every_word_keeps_the_pairs_record_at_p0_which_the_move_drops_and_no_run_of_hops_leaves_the_tied_joint_anywhere
title: Moving the world is no word from the occupant: every word keeps the pair's record at p0, which the move drops;
 and no run of hops leaves the tied joint at any pair of places, times any Gaussian number but nought
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-14 13:18 Pacific: "yes", to take on the Auditor's item for record 156's
 exit (ii), moving the world as a native fragment (MSG 425 §4; the Auditor's 165 and 166; TARGET B29 §4). Used: the
 tied grid (APFPaper6.TiedGrid) and the one world (APFOne); Sib's packet 33 for the tied grid (the tied grid moved
 one place, both ways together: movePlace, moveRcT, moveStT); B29a to B29d (rows 1595 to 1599).
status: PROVED for the worlds as supplied; research row under record 196. No claim beyond the statement.
statement: (1) No fragment of the tied grid erases a record, so no word of it does. (2) In the one world, no word
 erases a record of the grid. (3) A moved place is another place; so the occupant moved one place, along any axis
 either way, does not keep the pair's record at p0. (4) So no word of the tied grid takes the occupant's state to
 its move; and no word of the one world from the occupant at gTwo leaves the grid's half moved, whatever it does to
 the marks. (5) What a hop of either way carries has a heading of one way empty, so it is never the tied joint
 times a Gaussian number other than nought; nor is what any run with a hop carries. (6) The occupant moved holds the
 tied joint at the moved place, both ways there. (7) So the field that a run's word with a hop leaves from the
 occupant is never the tied joint at one place, times a Gaussian number other than nought; in particular it is never
 the moved occupant's field.
note: What it means for the Auditor's item. As typed, moving the world is not a native fragment, and no native word
 does it from the occupant: by (4) for the whole state, through the records; by (7) for the field alone, for every
 run of hops. So the item cannot be met by building in the world as supplied. It is met only by a ruling: that the
 move is a symmetry of the world (packet 33: a moved word executes exactly when the word does, with the same bill,
 so one profile stays one), not a fragment; or by a change of what the world keeps. Not by this file: words with
 ticks and no makings, or with the pair's making, for the field alone. No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of
 their clauses, is discharged.
-/
import Theorems.Thm_APFOne_B29d_the_bill_the_occupants_protocol_with_a_runs_word_appended_keeps_its_three_records_and_one_per_making_and_is_in_the_class_exactly_when_the_capacity_covers_that
import Theorems.Thm_APFSib_moving_the_tied_grid_one_place_both_ways_together_keeps_one_profile_one_so_by_row_540_a_tied_joint_held_at_one_place_moved_reaches_the_grid_of_three_axes

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper6
open APFSib.MobiusOccupant.JointRuns

namespace APFOne.TiedHops

/-- 1. No fragment of the tied grid erases a record. -/
theorem no_fragment_of_the_tied_grid_erases_a_record {g g' : TiedGrid.Ctx} (f : TiedGrid.Fr g g')
    (x : TiedGrid.St) (r : TiedGrid.Rc) (hr : x.1 r = true) : (TiedGrid.act f x).1 r = true := by
  cases f with
  | rd => exact hr
  | rdPair => exact hr
  | mk w p s =>
    show Function.update x.1 (TiedGrid.wayRec w g p s) true r = true
    by_cases h : r = TiedGrid.wayRec w g p s
    · subst h; simp
    · rw [Function.update_of_ne h]; exact hr
  | mkPair p u =>
    show Function.update x.1 (TiedGrid.pairRec g p u) true r = true
    by_cases h : r = TiedGrid.pairRec g p u
    · subst h; simp
    · rw [Function.update_of_ne h]; exact hr
  | tick1 => exact hr
  | tick2 => exact hr

/-- 1. So no word of the tied grid erases a record. -/
theorem no_word_of_the_tied_grid_erases_a_record {g g' : TiedGrid.Ctx} (W : Word TiedGrid.Fr g g') :
    ∀ (x y : TiedGrid.St), Executes TiedGrid.step W x y → ∀ r, x.1 r = true → y.1 r = true := by
  induction W with
  | nil g =>
    intro x y hxy r hr
    have e : x = y := hxy
    subst e
    exact hr
  | cons f W ih =>
    intro x y hW r hr
    obtain ⟨z, ⟨-, hz⟩, hrest⟩ := hW
    subst hz
    exact ih _ y hrest r (no_fragment_of_the_tied_grid_erases_a_record f x r hr)

/-- 2. In the one world, no fragment erases a record of the grid. -/
theorem no_fragment_of_the_one_world_erases_a_record_of_the_grid {g g' : APFOne.Ctx} (f : APFOne.Fr g g')
    (X : APFOne.St g) (r : TiedGrid.Rc) (hr : X.1.1 r = true) : (APFOne.act f X).1.1 r = true := by
  cases f with
  | grid b f => exact no_fragment_of_the_tied_grid_erases_a_record f X.1 r hr
  | marks a f => exact hr
  | knockBoth a => exact hr

/-- 2. So in the one world no word erases a record of the grid. -/
theorem no_word_of_the_one_world_erases_a_record_of_the_grid {g g' : APFOne.Ctx} (W : Word APFOne.Fr g g') :
    ∀ (X : APFOne.St g) (Y : APFOne.St g'), Executes APFOne.step W X Y → ∀ r, X.1.1 r = true → Y.1.1 r = true := by
  induction W with
  | nil g =>
    intro X Y hXY r hr
    have e : X = Y := hXY
    subst e
    exact hr
  | cons f W ih =>
    intro X Y hW r hr
    obtain ⟨Z, ⟨-, hZ⟩, hrest⟩ := hW
    subst hZ
    exact ih _ Y hrest r (no_fragment_of_the_one_world_erases_a_record_of_the_grid f X r hr)

/-- 3. A moved place is another place. -/
theorem a_moved_place_is_another_place (h : Fin 3 × Bool) (p : V3) :
    APFSib.MobiusOccupant.MovedGrid.movePlace h p ≠ p := by
  obtain ⟨k, b⟩ := h
  intro e
  have ex := congrArg V3.x e
  have ey := congrArg V3.y e
  have ez := congrArg V3.z e
  fin_cases k <;> cases b <;>
    simp [APFSib.MobiusOccupant.MovedGrid.movePlace, MarkGrid.ahead, MarkGrid.behind] at ex ey ez

/-- 3. So the occupant moved one place, along any axis either way, does not keep the pair's record at `p0`. -/
theorem the_occupant_moved_does_not_keep_the_pairs_record_at_p0 (h : Fin 3 × Bool) (p0 : V3) :
    (APFSib.MobiusOccupant.MovedTiedGrid.moveStT h (TiedGrid.occ p0)).1 (TiedGrid.pairRec (0, 0) p0 false) =
      false := by
  show decide (Sum.inr (APFSib.MobiusOccupant.MovedGrid.movePlace (h.1, !h.2) p0, (0 : Fin 3), (0 : Fin 3), false) =
    (Sum.inr (p0, (0 : Fin 3), (0 : Fin 3), false) : TiedGrid.Rc)) = false
  rw [decide_eq_false_iff_not]
  intro e
  exact a_moved_place_is_another_place (h.1, !h.2) p0 (congrArg Prod.fst (Sum.inr_injective e))

/-- 4. So no word of the tied grid takes the occupant's state to its move. -/
theorem no_word_of_the_tied_grid_takes_the_occupant_to_its_move (h : Fin 3 × Bool) (p0 : V3)
    {g g' : TiedGrid.Ctx} (W : Word TiedGrid.Fr g g') :
    ¬ Executes TiedGrid.step W (TiedGrid.occ p0) (APFSib.MobiusOccupant.MovedTiedGrid.moveStT h (TiedGrid.occ p0)) := by
  intro hW
  have hk := no_word_of_the_tied_grid_erases_a_record W _ _ hW (TiedGrid.pairRec (0, 0) p0 false)
    (decide_eq_true rfl)
  rw [the_occupant_moved_does_not_keep_the_pairs_record_at_p0] at hk
  exact Bool.false_ne_true hk

/-- 4. And no word of the one world from the occupant at `gTwo` leaves the grid's half moved, whatever it does to the
marks. -/
theorem no_word_of_the_one_world_moves_the_occupants_grid (h : Fin 3 × Bool) (p0 : V3) {g' : APFOne.Ctx}
    (W : Word APFOne.Fr APFOne.gTwo g') (Y : APFOne.St g')
    (hY : Y.1 = APFSib.MobiusOccupant.MovedTiedGrid.moveStT h (APFOne.occTwo p0).1) :
    ¬ Executes APFOne.step W (APFOne.occTwo p0) Y := by
  intro hW
  have hk := no_word_of_the_one_world_erases_a_record_of_the_grid W _ _ hW (TiedGrid.pairRec (0, 0) p0 false)
    (decide_eq_true rfl)
  rw [hY] at hk
  rw [show (APFOne.occTwo p0).1 = TiedGrid.occ p0 from rfl, the_occupant_moved_does_not_keep_the_pairs_record_at_p0]
    at hk
  exact Bool.false_ne_true hk

/-- 5. The tied joint times a Gaussian number. -/
theorem the_tied_joint_times_a_gaussian_number (c1 c2 : ℤ) :
    TwoWays.jcmul c1 c2 TwoWays.singlet = (⟨0, 0, c1, c2⟩, ⟨-c1, -c2, 0, 0⟩) := by
  simp only [TwoWays.jcmul, TwoWays.cmul, TwoWays.singlet, Prod.mk.injEq, Num4.mk.injEq]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> ring

/-- 5. What a hop of either way carries is never the tied joint times a Gaussian number other than nought. -/
theorem what_a_hop_carries_is_never_the_tied_joint_times_a_gaussian_number_but_nought (w s : Bool)
    (J : TwoWays.Joint2) (c1 c2 : ℤ) (hc : (c1, c2) ≠ (0, 0)) :
    carriedBy w s J ≠ TwoWays.jcmul c1 c2 TwoWays.singlet := by
  rw [the_tied_joint_times_a_gaussian_number]
  intro e
  apply hc
  have h1 := congrArg (fun K : TwoWays.Joint2 => (K.1.r, K.1.x, K.1.y, K.1.z, K.2.r, K.2.x, K.2.y, K.2.z)) e
  cases w <;> cases s <;>
    simp [carriedBy, carriedFirst, carriedSecond, TwoWaysGrid.swapJ, MarkWorld.partOn] at h1 <;>
    simp only [Prod.mk.injEq] <;> omega

/-- 5. Nor is what any run with a hop carries. -/
theorem what_a_run_with_a_hop_carries_is_never_the_tied_joint_times_a_gaussian_number_but_nought
    (r : List (Bool × Fin 3 × Bool)) (hr : r ≠ []) (J : TwoWays.Joint2) (c1 c2 : ℤ) (hc : (c1, c2) ≠ (0, 0)) :
    jointCarried r J ≠ TwoWays.jcmul c1 c2 TwoWays.singlet := by
  induction r generalizing J with
  | nil => exact absurd rfl hr
  | cons h t ih =>
    obtain ⟨w, k, s⟩ := h
    show jointCarried t (if w then carriedFirst s J else carriedSecond s J) ≠ _
    by_cases ht : t = []
    · subst ht
      cases w
      · exact what_a_hop_carries_is_never_the_tied_joint_times_a_gaussian_number_but_nought false s J c1 c2 hc
      · exact what_a_hop_carries_is_never_the_tied_joint_times_a_gaussian_number_but_nought true s J c1 c2 hc
    · exact ih ht _

/-- 6. The occupant moved holds the tied joint at the moved place, both ways there. -/
theorem the_occupant_moved_holds_the_tied_joint_at_the_moved_place (h : Fin 3 × Bool) (p0 : V3) :
    (APFSib.MobiusOccupant.MovedTiedGrid.moveStT h (TiedGrid.occ p0)).2 =
      TwoWaysGrid.onlyAtJ (APFSib.MobiusOccupant.MovedGrid.movePlace h p0)
        (APFSib.MobiusOccupant.MovedGrid.movePlace h p0) TwoWays.singlet := by
  funext p q
  have e : ∀ p' : V3, APFSib.MobiusOccupant.MovedGrid.movePlace (h.1, !h.2) p' = p0 ↔
      p' = APFSib.MobiusOccupant.MovedGrid.movePlace h p0 := by
    intro p'
    rw [APFSib.MobiusOccupant.MovedTiedGrid.moved_place_eq_iff (h.1, !h.2) p0 p', Bool.not_not]
  show TwoWaysGrid.onlyAtJ p0 p0 TwoWays.singlet (APFSib.MobiusOccupant.MovedGrid.movePlace (h.1, !h.2) p)
    (APFSib.MobiusOccupant.MovedGrid.movePlace (h.1, !h.2) q) = _
  simp only [TwoWaysGrid.onlyAtJ, e]

/-- 7. So the field that a run's word with a hop leaves from the occupant is never the tied joint at one place, times
a Gaussian number other than nought. -/
theorem the_field_a_runs_word_leaves_from_the_occupant_is_never_the_tied_joint_at_one_place (p0 : V3)
    (hs : List (Bool × Bool)) (hne : hs ≠ []) (P : V3) (c1 c2 : ℤ) (hc : (c1, c2) ≠ (0, 0)) :
    jointRunField (jointRunOf APFOne.gTwo.1 hs) (TwoWaysGrid.onlyAtJ p0 p0 TwoWays.singlet) ≠
      TwoWaysGrid.onlyAtJ P P (TwoWays.jcmul c1 c2 TwoWays.singlet) := by
  have hr : jointRunOf APFOne.gTwo.1 hs ≠ [] := by
    cases hs with
    | nil => exact absurd rfl hne
    | cons x t => simp [jointRunOf]
  rw [a_joint_run_carries_a_joint_at_one_pair_of_places_to_the_pair_it_reaches]
  intro e
  have eP := congrFun (congrFun e P) P
  simp only [TwoWaysGrid.onlyAtJ, and_self, if_true] at eP
  split_ifs at eP with hP
  · exact what_a_run_with_a_hop_carries_is_never_the_tied_joint_times_a_gaussian_number_but_nought _ hr _ c1 c2 hc eP
  · apply hc
    rw [the_tied_joint_times_a_gaussian_number] at eP
    have h1 := congrArg (fun K : TwoWays.Joint2 => (K.2.r, K.2.x)) eP
    simp [TwoWaysGrid.zeroJ] at h1
    simp only [Prod.mk.injEq]
    omega

/-- 7. In particular it is never the moved occupant's field. -/
theorem the_field_a_runs_word_leaves_from_the_occupant_is_never_the_moved_occupants_field (p0 : V3)
    (hs : List (Bool × Bool)) (hne : hs ≠ []) (h : Fin 3 × Bool) :
    jointRunField (jointRunOf APFOne.gTwo.1 hs) (APFOne.occTwo p0).1.2 ≠
      (APFSib.MobiusOccupant.MovedTiedGrid.moveStT h (TiedGrid.occ p0)).2 := by
  rw [the_occupant_moved_holds_the_tied_joint_at_the_moved_place]
  have e1 : TwoWays.singlet = TwoWays.jcmul 1 0 TwoWays.singlet := by
    rw [the_tied_joint_times_a_gaussian_number]; rfl
  rw [e1]
  exact the_field_a_runs_word_leaves_from_the_occupant_is_never_the_tied_joint_at_one_place p0 hs hne _ 1 0
    (by simp)

end APFOne.TiedHops
