/-
APF Foundation Ledger — private research, Seeker 215
name: APFSeeker_the_original_finite_box_grows_by_at_most_the_two_neighbor_images_of_one_tick
title: Exchanging the ways preserves the law and one tick keeps the support finite
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, APFOne, Dirac walk row 1655, mirror row 1982, Seeker 213 and 214.
statement: Exchanging the ways preserves the law and one tick keeps the support finite. The original supplied trial and the shifted readings are fixed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_ThePositionSignAndTwoReadingsAtTheThirdRootOfUnity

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

theorem reverse (F : JField) (h : native F) : native (Mirror209.flip F) := by
  obtain ⟨⟨s,f⟩,c,hc,r⟩ := h
  refine ⟨⟨s,?_⟩,c,hc,?_⟩
  · intro p q e
    simp [Mirror209.flip,swapJ,f q p e.symm,zeroJ]
  · intro p q
    have t := r q p
    rw [mul_right_comm c] at t
    simp only [jointLaw,rowLaw,toC,neg_neg] at t ⊢
    exact ⟨⟨t.1.1,t.2.1⟩,t.1.2,t.2.2⟩

theorem boxStep (F : JField) (k : Fin 3) (h : finiteBox F) :
    finiteBox (tickSecond k F) := by
  classical
  obtain ⟨s,f⟩ := h
  let t := s ∪ s.image (ahead k) ∪ s.image (behind k)
  refine ⟨t,?_⟩
  intro p q e
  have a : F p (behind k q) = zeroJ := by
    apply f
    rcases e with e|e
    · exact Or.inl fun hp => e (by simp [t,hp])
    · right
      intro hq
      have y : q ∈ s.image (ahead k) :=
        Finset.mem_image.mpr ⟨_,hq,by fin_cases k <;> simp [ahead,behind]⟩
      exact e (by simp [t,y])
  have b : F p (ahead k q) = zeroJ := by
    apply f
    rcases e with e|e
    · exact Or.inl fun hp => e (by simp [t,hp])
    · right
      intro hq
      have y : q ∈ s.image (behind k) :=
        Finset.mem_image.mpr ⟨_,hq,by fin_cases k <;> simp [ahead,behind]⟩
      exact e (by simp [t,y])
  simp [tickSecond,tickField,a,b,zeroJ,relay]

theorem flipBack (F : JField) : Mirror209.flip (Mirror209.flip F) = F := by
  rfl

theorem lawZero (c : ℂ) : jointLaw c zeroJ := by
  simp [jointLaw,rowLaw,toC,zeroJ]
end

end Seeker.Return215
