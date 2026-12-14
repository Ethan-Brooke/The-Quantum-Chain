/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-13; not gated, not reviewed, not proposed for landing)
name: APFSib_F1_split_a_familys_step_is_done_alike_exactly_when_it_goes_side_by_side_and_one_member_to_one_and_keeping_one_oriented_multiplicity_does_not_give_side_by_side
title: F1 split. A family's step is done alike exactly when it goes side by side and one member to one; and keeping
 one oriented multiplicity does not give side by side
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 06:49 ("Proceed"), on M6: draft v3's F1 worked as a derivation. Used: the
 master's Drawing, once and omult (row 517); the packet's carry and its twin theorems (ninth packet); this packet's
 DoneAlike, SideBySide, OneToOne, KeepsOneOM and the control world.
status: THEOREMS. Not a ruling. Nothing here derives F1. It splits F1 into three clauses and shows that one of them,
 side by side, is not given by the other two.
statement: in words. A family is a drawing of its members' marks; a family's step is a map of drawings.
 1. (done_alike_iff) A step is done to every member alike exactly when it goes side by side (the step on two parts
    drawn side by side is their steps side by side) and sends one member to one member.
 2. (done_alike_by_a_twin_respecting_map_iff) With a twin that undoes itself and moves every mark: a step is done
    alike by a map that respects the twin exactly when it goes side by side, sends one member to one member, and
    keeps one oriented multiplicity.
 3. (keeping_one_oriented_multiplicity_and_one_to_one_do_not_give_side_by_side) In a world of two rings, each with a
    mark and its twin, a step that reads the whole drawing keeps one oriented multiplicity and sends one member to
    one member, but does not go side by side, so it is not done alike.
 So F1, as the family ends use it, is three clauses: one to one (for holds, record 193: a hold sends a context to a
 context); keeping one oriented multiplicity (D-OM along the step); and side by side. The third is not given by the
 other two, nor by the oriented-multiplicity sentence, which speaks of readings, not steps. It is the superposition
 of a family's steps over its parts.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_AFamilysStepDoneAlikeSideBySideOneMemberToOneAndKeepingOneOrientedMultiplicityAndAStepThatActsOnTheWholeDrawing
import Theorems.Thm_APFSib_a_step_done_to_each_member_keeps_one_oriented_multiplicity_exactly_when_it_respects_the_twin_the_occupants_own_steps_do_even_called_and_reading_a_way_against_its_reverse_does_not

set_option autoImplicit false

namespace APFSib.MobiusOccupant.FamilySteps

open APFOriented APFSib.MobiusOccupant.OwnSteps APFSib.MobiusOccupant.TwinRespect

section General

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem drawing_eq_sum (c : Drawing X) : c = ∑ x, c x • once x := by
  funext y
  simp [Finset.sum_apply, once]

theorem carry_eq_sum (φ : X → X) (c : Drawing X) : carry φ c = ∑ x, c x • once (φ x) := by
  funext y
  simp only [carry, Finset.sum_apply, Pi.smul_apply, once, smul_eq_mul, mul_ite, mul_one, mul_zero]
  exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp_all

/-- 1. A step is done alike exactly when it goes side by side and sends one member to one member. -/
theorem done_alike_iff (F : Drawing X → Drawing X) : DoneAlike F ↔ SideBySide F ∧ OneToOne F := by
  constructor
  · rintro ⟨φ, hφ⟩
    exact ⟨fun c c' => by rw [hφ, hφ, hφ, carry_add], fun x => ⟨φ x, by rw [hφ, carry_once]⟩⟩
  · rintro ⟨hadd, hone⟩
    choose φ hφ using hone
    refine ⟨φ, fun c => ?_⟩
    let G : Drawing X →+ Drawing X := AddMonoidHom.mk' F hadd
    have hG : ∀ d, G d = F d := fun _ => rfl
    rw [← hG, drawing_eq_sum c, map_sum, carry_eq_sum, ← drawing_eq_sum c]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_zsmul, hG, hφ]

/-- 2. Done alike by a map that respects the twin, exactly when side by side, one to one, and keeping one
oriented multiplicity. -/
theorem done_alike_by_a_twin_respecting_map_iff (tw : X → X) (htw : ∀ x, tw (tw x) = x) (hfree : ∀ x, tw x ≠ x)
    (F : Drawing X → Drawing X) :
    (SideBySide F ∧ OneToOne F ∧ KeepsOneOM tw F) ↔
      ∃ φ : X → X, (∀ x, φ (tw x) = tw (φ x)) ∧ ∀ c, F c = carry φ c := by
  constructor
  · rintro ⟨hadd, hone, hk⟩
    obtain ⟨φ, hφ⟩ := (done_alike_iff F).2 ⟨hadd, hone⟩
    refine ⟨φ, ?_, hφ⟩
    refine (a_map_keeps_one_oriented_multiplicity_exactly_when_it_respects_the_twin tw φ htw hfree).1 ?_
    intro c c' h
    rw [← hφ, ← hφ]
    exact hk c c' h
  · rintro ⟨φ, htwφ, hφ⟩
    obtain ⟨hadd, hone⟩ := (done_alike_iff F).1 ⟨φ, hφ⟩
    refine ⟨hadd, hone, fun c c' h => ?_⟩
    rw [hφ, hφ]
    exact a_map_that_respects_the_twin_keeps_one_oriented_multiplicity tw φ htw htwφ c c' h

end General

theorem tw2_tw2 (x : Bool × Bool) : tw2 (tw2 x) = x := by
  simp [tw2]

theorem swapRing_respects (x : Bool × Bool) : swapRing (tw2 x) = tw2 (swapRing x) := by
  simp [swapRing, tw2]

theorem omSize_once (x : Bool × Bool) : omSize (once x) ≤ 2 := by
  rcases x with ⟨a, b⟩
  cases a <;> cases b <;> decide +kernel

theorem wholeStep_keeps_one_OM : KeepsOneOM tw2 wholeStep := by
  intro c c' h
  have hs : omSize c = omSize c' := by simp only [omSize, h]
  unfold wholeStep
  rw [hs]
  split_ifs
  · exact h
  · exact a_map_that_respects_the_twin_keeps_one_oriented_multiplicity tw2 swapRing tw2_tw2 swapRing_respects c c' h

theorem wholeStep_one_to_one : OneToOne wholeStep :=
  fun x => ⟨x, by simp [wholeStep, omSize_once x]⟩

theorem wholeStep_not_side_by_side : ¬ SideBySide wholeStep := by
  intro h
  have e := congrFun (h (once (false, false)) (once (true, true))) (false, false)
  revert e
  decide +kernel

/-- 3. Keeping one oriented multiplicity and sending one member to one member do not give side by side, so they do
not make a family's step done alike. -/
theorem keeping_one_oriented_multiplicity_and_one_to_one_do_not_give_side_by_side :
    ∃ F : Drawing (Bool × Bool) → Drawing (Bool × Bool),
      KeepsOneOM tw2 F ∧ OneToOne F ∧ ¬ SideBySide F ∧ ¬ DoneAlike F :=
  ⟨wholeStep, wholeStep_keeps_one_OM, wholeStep_one_to_one, wholeStep_not_side_by_side,
    fun hd => wholeStep_not_side_by_side ((done_alike_iff wholeStep).1 hd).1⟩

end APFSib.MobiusOccupant.FamilySteps
