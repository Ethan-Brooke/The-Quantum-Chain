/-
name: APFSEO_No_hold_of_two_rings_outputs_can_be_cut_into_eight_equal_holds_unless_it_moves_nothing_so_no_family_of_such_holds_that_adds_up_in_time_moves_anything
title: No hold of two rings outputs can be cut into eight equal holds unless it moves nothing, so no family of such holds that adds up in time moves anything
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Can two APF rings carry a coherent half-flip?" (Closet apf-seo/mobius-two-rings-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. eight_steps: any one hold taken eight times is back.
 2. no_nontrivial_time_law: a family of holds, one for each real time, that adds up is still.
 3. phases_injective: the phases tell the outputs.
note: An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSEO_On_two_rings_read_by_sum_and_difference_the_second_rings_quarter_turn_is_a_half_step_of_the_exchange_though_no_hold_taken_twice_exchanges_the_two_phases_themselves
import Definitions.Def_APFSEO_TwoHeldRingsReadByHalfTheirSumAndHalfTheirDifference

set_option autoImplicit false

namespace TwoRingStudy

open APFSib.MobiusOccupant.ContextHoldReach

open MobiusStudy Complex

private theorem perm2 (σ : Equiv.Perm (Fin 2)) (r : Fin 2) : σ (σ r) = r := by
  by_cases h : σ r = r
  · rw [h,h]
  have hh : σ (σ r) ≠ σ r := σ.injective.ne h
  omega

private theorem fourth (b c : Bool) : unitOf b c ^ 4 = 1 := by
  have e : I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Complex.I_sq]
    norm_num
  cases b <;> cases c <;> norm_num [unitOf,e]
  rw [neg_pow, e]
  norm_num

private theorem ph_inj (a b c d : Bool) (h : ph a b = ph c d) : a = c ∧ b = d := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  cases a <;> cases b <;> cases c <;> cases d <;>
    first | exact ⟨rfl,rfl⟩ | (norm_num [ph] at hr <;> norm_num [ph] at hi)

theorem phases_injective {n : ℕ} : Function.Injective (phases (n:=n)) := by
  intro a b h
  funext ⟨j,k⟩
  have e := ph_inj (a (j,false)) (a (j,true)) (b (j,false)) (b (j,true)) (congrFun h j)
  cases k
  · exact e.1
  · exact e.2

theorem eight_steps {F : Raw → Raw} (h : OutputForm F) (o : Raw) :
    F (F (F (F (F (F (F (F o))))))) = o := by
  obtain ⟨⟨π,s,rfl⟩,hr⟩ := h
  obtain ⟨σ,b,c,e⟩ := (respects_iff π s).mp hr
  let u := fun j => unitOf (b j) (c j)
  have act (x : Raw) (j : Fin 2) :
      phases (rearr π s (rearr π s x)) j = (u j * u (σ j)) * phases x j := by
    rw [e, e, phase_rule, phase_rule, perm2,mul_assoc]
  apply phases_injective
  funext j
  have hu : (u j * u (σ j))^4 = 1 := by rw [mul_pow]; simp [u,fourth]
  rw [act,act,act,act,← mul_assoc,← mul_assoc,← mul_assoc]
  rw [show u j * u (σ j) * (u j * u (σ j)) * (u j * u (σ j)) * (u j * u (σ j)) =
    1 by exact (show _ = (u j * u (σ j))^4 by ring).trans hu, one_mul]

/-- Even eight equal substeps *inside the raw output class* are too many
    to implement any nonidentity action. No continuity premise is needed. -/
theorem no_nontrivial_time_law (T : ℝ → Raw → Raw)
    (allowed : ∀ t, OutputForm (T t))
    (add : ∀ t u x, T (t + u) x = T t (T u x)) (t : ℝ) (o : Raw) : T t o = o := by
  have h := eight_steps (allowed (t/8)) o
  simp only [← add] at h
  have he : t/8 + (t/8 + (t/8 + (t/8 + (t/8 + (t/8 + (t/8 + t/8)))))) = t := by ring
  rwa [he] at h

end TwoRingStudy
