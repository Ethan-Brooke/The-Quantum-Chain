/-
APF Foundation Ledger — private research, Seeker 215
name: APFSeeker_the_two_components_of_any_reached_row_split_into_a_root_three_part_and_an_integer_part
title: Conjugate pairing separates the two coefficient classes for both components of the actual row
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, APFOne, Dirac walk row 1655, mirror row 1982, Seeker 213 and 214.
statement: Conjugate pairing separates the two coefficient classes for both components of the actual row. The original supplied trial and the shifted readings are fixed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_integer_and_root_three_parts_have_no_common_nonzero_entry
import Theorems.Thm_APFSeeker_the_symmetric_part_of_each_site_phase_has_an_integer_trace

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

theorem total (S : Finset V3) (f : V3 → ℂ) (h : ∀ q, integral (f q)) :
    integral (∑ q ∈ S, f q) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,0,by simp⟩
  | @insert a s hs ih =>
    rw [Finset.sum_insert hs]
    exact plusIntegral (h a) ih

theorem splitValues (S : Finset V3) (f : V3 → ℂ) (c : ℂ)
    (hz : ∀ q, q ∉ S → f q = 0) (hi : ∀ q, integral (f q))
    (hc : ∀ q, conj (f q) = c * tag q * f q) :
    let v := ∑' q, ph mode q * f q
    let w := ∑' q, ph (shifted mode) q * f q
    gap (v - conj (c*w)) ∧ integral (v + conj (c*w)) := by
  have trim (a : Momentum) :
      (∑' q, ph a q * f q) = ∑ q ∈ S, ph a q * f q := by
    apply tsum_eq_sum
    intro q h
    rw [hz q h,mul_zero]
  have one (q : V3) : conj (c * (ph (shifted mode) q * f q)) =
      conj (ph mode q) * f q := by
    have eq : c * (ph (shifted mode) q * f q) = ph mode q * conj (f q) := by
      rw [shift,hc]
      ring
    rw [eq,map_mul,starRingEnd_self_apply]
  dsimp only
  rw [trim,trim,Finset.mul_sum,map_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  constructor
  · apply accumulate
    intro q
    rw [one,← sub_mul]
    obtain ⟨x,y,e⟩ := hi q
    rw [e]
    exact siteGap _ _ _
  · apply total
    intro q
    rw [one,← add_mul]
    obtain ⟨x,y,e⟩ := hi q
    rw [e]
    exact traceSite _ _ _

theorem parts {g : Ctx} (x : St g) (h : native x.1.2) :
    let v := reading mode (sampleRow x)
    let w := reading (shifted mode) (sampleRow x)
    ∃ c, unitFour c ∧
      (gap (v.1 - conj (c*w.1)) ∧ integral (v.1 + conj (c*w.1))) ∧
      (gap (v.2 - conj (-c*w.2)) ∧ integral (v.2 + conj (-c*w.2))) := by
  obtain ⟨⟨s,e⟩,c,hc,r⟩ := h
  have z (q) (n : q ∉ s) : sampleRow x q = (0,0) := by
    simp [sampleRow,e site q (Or.inr n),zeroJ,toC]
  have l (q) : rowLaw (c * tag q) (x.1.2 site q).1 := by
    have t := (r site q).1
    rw [show tag site = 1 by simp [tag,ph,phaseAt,site],mul_one] at t
    exact t
  refine ⟨c,hc,splitValues s (fun q => (sampleRow x q).1) c ?_ ?_ ?_,
    splitValues s (fun q => (sampleRow x q).2) (-c) ?_ ?_ ?_⟩
  · exact fun q n => congrArg Prod.fst (z q n)
  · exact fun q => ⟨(x.1.2 site q).1.r,(x.1.2 site q).1.x,rfl⟩
  · exact fun q => (l q).1
  · exact fun q n => congrArg Prod.snd (z q n)
  · exact fun q => ⟨(x.1.2 site q).1.y,(x.1.2 site q).1.z,rfl⟩
  · intro q
    rw [neg_mul]
    exact (l q).2
end

end Seeker.Return215
