/-
APF Foundation Ledger — private research, Seeker 215
name: APFSeeker_the_conjugation_rule_descends_to_the_two_readings_of_the_receiver_at_the_same_momentum
title: At the chosen momentum every reached pair obeys one arithmetic condition on its two lower entries
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, APFOne, Dirac walk row 1655, mirror row 1982, Seeker 213 and 214.
statement: At the chosen momentum every reached pair obeys one arithmetic condition on its two lower entries. The original supplied trial and the shifted readings are fixed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_every_original_word_after_service_preserves_one_position_phase_across_the_whole_joint_field
import Theorems.Thm_APFSeeker_at_two_pi_over_three_the_difference_of_the_two_phases_is_a_multiple_of_root_three
import Theorems.Thm_APFSeeker_the_second_coupled_value_cannot_equal_its_shift_in_any_allowed_phase

set_option autoImplicit false
namespace Seeker.Return215
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst tickSecond onlyAtJ gainPair swapJ madeFirstF madeSecondF)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open APFOne.TicksBeforePair (site)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Coupling (height)
open Seeker.Mirror209 Seeker.Profile210 Seeker.Relay212 Seeker.Hands213 Seeker.Scope214
open APFSib.MirrorNode
open Complex Matrix
open scoped ComplexConjugate
noncomputable section

theorem accumulate (S : Finset V3) (f : V3 → ℂ) (h : ∀ q, gap (f q)) :
    gap (∑ q ∈ S, f q) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,0,by simp⟩
  | @insert a s hs ih =>
    obtain ⟨x,y,z⟩ := ih
    obtain ⟨v,w,p⟩ := h a
    refine ⟨v+x,w+y,?_⟩
    rw [Finset.sum_insert hs,p,z]
    push_cast
    ring

theorem phaseSum (F : JField) (c : ℂ) (t : fieldLaw c F) (q : V3) :
    let z := (toC (F site q).1).2
    gap (ph mode q * z + conj (c * (ph (shifted mode) q * z))) := by
  let z := (toC (F site q).1).2
  have h : conj z = -(c * tag q)*z := by
    have h := (t site q).1.2
    rw [show tag site = 1 by simp [tag,ph,phaseAt,site],mul_one] at h
    exact h
  have e : c * (ph (shifted mode) q * z) = -(ph mode q * conj z) := by
    rw [shift,h]
    ring
  change gap (ph mode q * z + conj (c * (ph (shifted mode) q * z)))
  rw [e,map_neg,map_mul,starRingEnd_self_apply,← sub_eq_add_neg,← sub_mul]
  exact siteGap q _ _

theorem bothLower (x : Room) (h : native x.1.2) :
    ∃ c, unitFour c ∧ gap ((reading mode (rowAt x true)).2 +
      conj (c * (reading (shifted mode) (rowAt x true)).2)) := by
  obtain ⟨⟨s,f⟩,c,hc,a⟩ := h
  refine ⟨c,hc,?_⟩
  have finite (p : Momentum) : (reading p (rowAt x true)).2 =
      ∑ q ∈ s, ph p q * (toC (x.1.2 site q).1).2 := by
    apply tsum_eq_sum
    intro q hq
    simp [rowAt,selectRow,f site q (Or.inr hq),toC,zeroJ]
  rw [finite,finite,Finset.mul_sum,map_sum,← Finset.sum_add_distrib]
  exact accumulate s _ (phaseSum x.1.2 c a)

theorem blocked (x : Room) (h : native x.1.2)
    (v : (reading mode (rowAt x true)).2 = 64 - 32 * I)
    (w : (reading (shifted mode) (rowAt x true)).2 = 64 - 32 * I) : False := by
  obtain ⟨c,hc,z⟩ := bothLower x h
  rw [v,w] at z
  exact forbidden c hc z
end

end Seeker.Return215
