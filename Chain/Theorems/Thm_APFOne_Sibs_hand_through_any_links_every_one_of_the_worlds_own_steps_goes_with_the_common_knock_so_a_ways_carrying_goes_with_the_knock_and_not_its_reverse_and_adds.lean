/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-08; not gated, not reviewed)
name: APFOne_Sibs_hand_through_any_links_every_one_of_the_worlds_own_steps_goes_with_the_common_knock_so_a_ways_carrying_goes_with_the_knock_and_not_its_reverse_and_adds
title: Sib's hand, through any links, in tree form. Every one of the world's own steps (the tick, a making, the common
 knock, the occupant's knock at a point) goes with the common knock; so every run does; so a way's carrying at a place
 goes with the knock. The two hands exclude each other, so where a way's carrying carries two complex-independent
 numbers it goes with the knock and not with its reverse. And a way's carrying adds
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-08 10:06 Pacific: "Let's integrate sibs work on the hand next
 and then revisit the seeker's progress". A direction; not a ruling. Sib's MSG 240 (TheHand.lean, d622fce3…7e26,
 statements 1 to 6) and MSG 241 (TheHandOnTheTree.lean, fa5b8ef3…a9aa7, statements 1 to 3), built at this seat with
 her results. Her statements 1 to 6 of 240 are carried with her proofs, on the definitions beside this file, with the
 making added to her steps; her 241 statements 1 to 3 are the same on the tree's run. Her 241 statement 4 (naming the
 hand is naming W-04's count) is said of the tube form and stays beside the tree.
status: PROVED, of the definitions on file. That carryOne is what 13:28 means by a way's carrying is the reading the
 author confirmed to Sib at 10:01 (relayed, MSG 242); it is not recorded as a ruling at this seat until he confirms it
 here. Which quarter turn is named i stays a naming (Sib's 240, section 3; her DERIVATION of 5 December).
statement: in words.
 1. The occupant's knock at a point, and every one of the world's own steps, goes with the common knock.
 2. So every run of them does.
 3. So a way's carrying at any place, through any links, goes with the knock: 13:28, for a way's carrying.
 4. (Sib's) A carrying that goes with the knock and with its reverse takes every number to nought.
 5. The hand of a way's carrying is the knock's: where it carries two complex-independent numbers, it goes with the
    knock and not with its reverse.
 6. (Sib's) Doing nothing carries two complex-independent numbers, so 5's hypothesis can be met.
 7. A way's carrying adds.
 8. At nought links the tick is the grid's tick, so row 486's setting is a case of this.
note: Beside the chain. With the reading above, 13:28 for a way's carrying and its hand are theorems through any links,
 with no route through B01. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed,
 or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_AWaysCarryingThroughAnyLinksTheWorldsOwnStepsTickMakingCommonKnockAndTheOccupantsKnockTheirRunAndTheNumberHeldAloneRunAndReadThere
import Definitions.Def_APFOne_SibsCarryingReadAsTwoComplexNumbersAddingAndReversingANumberTheComplexDeterminantOfTwoPairsAndAPairTimesAComplexNumber
import Theorems.Thm_APFSib_the_grids_tick_read_through_quarter_turn_links_carries_a_quarter_turn_made_place_by_place_and_no_tick_through_links_carries_a_side_exchange

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links
open APFOne.SibsCarryingByComplexMultiples (toC add4 det2)

namespace APFOne.AWaysCarrying

theorem relay_iTurn (q : Num4) : APFPaper6.MarkWorld.relay (iTurn q) = iTurn (APFPaper6.MarkWorld.relay q) := by
  simp only [APFPaper6.MarkWorld.relay, iTurn_apply, Num4.mk.injEq]
  omega

theorem partOn_iTurn (s : Bool) (q : Num4) :
    APFPaper6.MarkWorld.partOn s (iTurn q) = iTurn (APFPaper6.MarkWorld.partOn s q) := by
  cases s <;> simp [APFPaper6.MarkWorld.partOn, iTurn_apply]

theorem onlyAt_iTurn (p : V3) (v : Num4) : onlyAt p (iTurn v) = fun x => iTurn (onlyAt p v x) := by
  funext x; simp only [onlyAt]; split_ifs
  · rfl
  · exact iTurn_zero.symm

theorem tick_iTurn (L : Fin 3 → V3 → ZMod 4) (k : Fin 3) (ψ : V3 → Num4) :
    tickThrough k (L k) (fun x => iTurn (ψ x)) = fun x => iTurn (tickThrough k (L k) ψ x) :=
  the_common_quarter_turn_needs_no_change_of_links k 1 (L k) ψ

theorem make_iTurn (q : V3) (s : Bool) (ψ : V3 → Num4) :
    makeW q s (fun x => iTurn (ψ x)) = fun x => iTurn (makeW q s ψ x) := by
  simp only [makeW]
  rw [partOn_iTurn, onlyAt_iTurn]

theorem knockAt_iTurn (q : V3) (ψ : V3 → Num4) :
    knockAtW q (fun x => iTurn (ψ x)) = fun x => iTurn (knockAtW q ψ x) := by
  funext x; simp only [knockAtW]; split_ifs <;> rfl

/-- 1. **Every one of the world's own steps goes with the common knock:** the tick through any links (Sib's), a
making, the common knock (by `rfl`), and the occupant's knock at a point. -/
theorem every_step_goes_with_the_common_knock (L : Fin 3 → V3 → ZMod 4) (k : Fin 3) (q : V3) (s : Bool)
    (ψ : V3 → Num4) :
    tickThrough k (L k) (fun x => iTurn (ψ x)) = (fun x => iTurn (tickThrough k (L k) ψ x)) ∧
    makeW q s (fun x => iTurn (ψ x)) = (fun x => iTurn (makeW q s ψ x)) ∧
    knockAtW q (fun x => iTurn (ψ x)) = (fun x => iTurn (knockAtW q ψ x)) :=
  ⟨tick_iTurn L k ψ, make_iTurn q s ψ, knockAt_iTurn q ψ⟩

/-- 2. **So every run goes with the common knock.** -/
theorem every_run_goes_with_the_common_knock (L : Fin 3 → V3 → ZMod 4) (l : List WorldStep) :
    ∀ ψ : V3 → Num4, runW L l (fun x => iTurn (ψ x)) = fun x => iTurn (runW L l ψ x) := by
  induction l with
  | nil => intro ψ; rfl
  | cons st l ih =>
    intro ψ
    cases st with
    | tick k => simp only [runW]; rw [tick_iTurn, ih]
    | make q s => simp only [runW]; rw [make_iTurn, ih]
    | knock => simp only [runW]; exact ih _
    | knockAt q => simp only [runW]; rw [knockAt_iTurn, ih]

/-- 3. **A way's carrying at any place, through any links, goes with the knock.** -/
theorem a_ways_carrying_goes_with_the_knock (L : Fin 3 → V3 → ZMod 4) (l : List WorldStep) (p : V3) (v : Num4) :
    carryOne L l p (iTurn v) = iTurn (carryOne L l p v) := by
  simp only [carryOne, onlyAt_iTurn, every_run_goes_with_the_common_knock]

/-- 4. (Sib's 240, statement 4) **The two hands exclude each other.** -/
theorem going_with_the_knock_and_its_reverse_leaves_nought (C : Num4 → Num4)
    (h1 : ∀ q, C (iTurn q) = iTurn (C q)) (h3 : ∀ q, C (iTurn q) = iTurn (iTurn (iTurn (C q)))) (q : Num4) :
    C q = ⟨0, 0, 0, 0⟩ := by
  have e := (h1 q).symm.trans (h3 q)
  simp only [iTurn_apply, Num4.mk.injEq, neg_neg] at e
  obtain ⟨a, b, c, d⟩ := e
  ext <;> simp only <;> omega

theorem det2_zero_of_nought (C : Num4 → Num4) (hz : ∀ q, C q = ⟨0, 0, 0, 0⟩) (q1 q2 : Num4) :
    det2 (toC (C q1)) (toC (C q2)) = 0 := by
  rw [hz, hz]; simp [det2, toC]

/-- 5. **The hand of a way's carrying is the knock's.** -/
theorem the_hand_of_a_ways_carrying_is_the_knocks (L : Fin 3 → V3 → ZMod 4) (l : List WorldStep) (p : V3)
    (hspan : ∃ q1 q2, det2 (toC (carryOne L l p q1)) (toC (carryOne L l p q2)) ≠ 0) :
    (∀ q, carryOne L l p (iTurn q) = iTurn (carryOne L l p q)) ∧
      ¬ (∀ q, carryOne L l p (iTurn q) = iTurn (iTurn (iTurn (carryOne L l p q)))) := by
  refine ⟨a_ways_carrying_goes_with_the_knock L l p, fun h3 => ?_⟩
  obtain ⟨q1, q2, h⟩ := hspan
  exact h (det2_zero_of_nought _ (going_with_the_knock_and_its_reverse_leaves_nought _
    (a_ways_carrying_goes_with_the_knock L l p) h3) q1 q2)

/-- 6. (Sib's 240, statement 6) Doing nothing carries two complex-independent numbers. -/
theorem doing_nothing_carries_two_independent_numbers (L : Fin 3 → V3 → ZMod 4) (p : V3) :
    det2 (toC (carryOne L [] p ⟨1, 0, 0, 0⟩)) (toC (carryOne L [] p ⟨0, 0, 1, 0⟩)) ≠ 0 := by
  simp [carryOne, runW, onlyAt, det2, toC]

theorem relay_add (a b : Num4) :
    APFPaper6.MarkWorld.relay (add4 a b) = add4 (APFPaper6.MarkWorld.relay a) (APFPaper6.MarkWorld.relay b) := by
  simp only [APFPaper6.MarkWorld.relay, add4, Num4.mk.injEq]
  omega

theorem add4_zero : add4 ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by decide

theorem iTurn_add (a b : Num4) : iTurn (add4 a b) = add4 (iTurn a) (iTurn b) := by
  rw [iTurn_apply, iTurn_apply, iTurn_apply]
  simp only [add4, Num4.mk.injEq]
  exact ⟨by ring, trivial, by ring, trivial⟩

theorem iterate_add (m : ℕ) : ∀ a b : Num4, iTurn^[m] (add4 a b) = add4 (iTurn^[m] a) (iTurn^[m] b) := by
  induction m with
  | zero => intro a b; rfl
  | succ m ih => intro a b; rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, iTurn_add, ih]

theorem iPow_add4 (n : ZMod 4) (a b : Num4) : iPow n (add4 a b) = add4 (iPow n a) (iPow n b) :=
  iterate_add n.val a b

theorem tick_add (L : Fin 3 → V3 → ZMod 4) (k : Fin 3) (ψ φ : V3 → Num4) :
    tickThrough k (L k) (fun x => add4 (ψ x) (φ x)) =
      fun x => add4 (tickThrough k (L k) ψ x) (tickThrough k (L k) φ x) := by
  funext p
  simp only [tickThrough, relay_add, iPow_add4]
  rfl

theorem make_add (q : V3) (s : Bool) (ψ φ : V3 → Num4) :
    makeW q s (fun x => add4 (ψ x) (φ x)) = fun x => add4 (makeW q s ψ x) (makeW q s φ x) := by
  funext x
  simp only [makeW, onlyAt]
  split_ifs
  · cases s <;> simp [APFPaper6.MarkWorld.partOn, add4]
  · exact add4_zero.symm

theorem knockAt_add (q : V3) (ψ φ : V3 → Num4) :
    knockAtW q (fun x => add4 (ψ x) (φ x)) = fun x => add4 (knockAtW q ψ x) (knockAtW q φ x) := by
  funext x
  simp only [knockAtW]
  split_ifs
  · exact iTurn_add _ _
  · rfl

theorem every_run_adds (L : Fin 3 → V3 → ZMod 4) (l : List WorldStep) :
    ∀ ψ φ : V3 → Num4, runW L l (fun x => add4 (ψ x) (φ x)) = fun x => add4 (runW L l ψ x) (runW L l φ x) := by
  induction l with
  | nil => intro ψ φ; rfl
  | cons st l ih =>
    intro ψ φ
    cases st with
    | tick k => simp only [runW]; rw [tick_add, ih]
    | make q s => simp only [runW]; rw [make_add, ih]
    | knock =>
      simp only [runW]
      have e : (fun p => iTurn (add4 (ψ p) (φ p))) = fun p => add4 (iTurn (ψ p)) (iTurn (φ p)) := by
        funext p; exact iTurn_add _ _
      rw [e, ih]
    | knockAt q => simp only [runW]; rw [knockAt_add, ih]

/-- 7. **A way's carrying adds.** -/
theorem a_ways_carrying_adds (L : Fin 3 → V3 → ZMod 4) (l : List WorldStep) (p : V3) (a b : Num4) :
    carryOne L l p (add4 a b) = add4 (carryOne L l p a) (carryOne L l p b) := by
  have e : onlyAt p (add4 a b) = fun x => add4 (onlyAt p a x) (onlyAt p b x) := by
    funext x; simp only [onlyAt]; split_ifs
    · rfl
    · exact add4_zero.symm
  simp only [carryOne, e, every_run_adds]

/-- 8. **At nought links the tick is the grid's tick** (Sib's), so row 486's setting is the case of nought links. -/
theorem at_nought_links_the_tick_is_the_grids_tick (k : Fin 3) (ψ : V3 → Num4) :
    tickThrough k ((fun _ _ => (0 : ZMod 4) : Fin 3 → V3 → ZMod 4) k) ψ = tickField k ψ :=
  at_even_links_the_tick_through_links_is_the_grids_tick k ψ

end APFOne.AWaysCarrying
