/-
APF Foundation Ledger — private research, Seeker 216
name: APFSeeker_every_reached_first_row_has_one_weight_at_all_real_momenta
title: For every finite native execution the traveling row has the same spectral weight at every real momentum
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, original held ring 132 and 150, Seeker 213 and 215, Sib 510 and 523.
statement: For every finite native execution the traveling row has the same spectral weight at every real momentum. The word schedule is chosen. A computed site operation has no execution claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheSpectralWeightOfOneTravelingRow

set_option autoImplicit false

namespace Seeker.Mark216
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField zeroJ tickSecond)
open APFOne.TicksBeforePair (site)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.LoadedInlet (fly)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete home)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Prepare150 (atPhase reached knocks nextPhase)
open Seeker.Lineage091 (move91 flightWord91)
open Seeker.Mirror209 Seeker.Profile210 Seeker.Relay212 Seeker.Hands213 Seeker.Scope214
open Seeker.Return215 APFSib.MirrorNode
open Complex Matrix
open scoped ComplexConjugate
noncomputable section

theorem scaleWeight (d : ℂ) (v : C2) : weight (d • v) = normSq d * weight v := by
  simp only [weight,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,normSq_mul,mul_add]

theorem relayWeight (v : C2) : weight (cRelay v) = 2 * weight v := by
  simp [weight,cRelay,normSq_apply,mul_re,mul_im]
  ring

theorem phaseSize (t : ℂ) (e : t.im = 0) :
    normSq (Complex.exp (-(I*t))) = 1 ∧ normSq (Complex.exp (I*t)) = 1 := by
  simp [normSq_eq_norm_sq,Complex.norm_exp,mul_re,e]

theorem stepWeight (a : Momentum) (e : realFreq a) (k : Fin 3) (v : C2) :
    weight (cdiag (kAt a k) (cRelay v)) = 2 * weight v := by
  have h : (kAt a k).im = 0 := by
    fin_cases k <;> simp [kAt,e.1,e.2.1,e.2.2]
  obtain ⟨x,y⟩ := phaseSize _ h
  rw [← relayWeight]
  simp only [weight,cdiag,normSq_mul,x,y,one_mul]

theorem pointWeight {F : Packet} {q : V3} (s : ∀ p, p ≠ q → F p = 0)
    (a : Momentum) (e : realFreq a) : weight (reading a F) = weight (F q) := by
  have t : (phaseAt a q).im = 0 := by
    simp [phaseAt,mul_im,e.1,e.2.1,e.2.2]
  have u : normSq (ph a q) = 1 := (phaseSize _ t).1
  unfold reading
  rw [tsum_eq_single q (fun p n => by simp [s p n]),tsum_eq_single q (fun p n => by simp [s p n])]
  simp only [weight,normSq_mul,u,one_mul]

theorem flat {j : Fin 3} {F : JField} (src : Seeded j F)
    {a b : Momentum} (ha : realFreq a) (hb : realFreq b) :
    bounded (traveling F) ∧ weight (reading a (traveling F)) = weight (reading b (traveling F)) := by
  induction src with
  | @seed G _ col =>
    obtain ⟨q,s⟩ := col
    have t (p : V3) (n : p ≠ q) : traveling G p = 0 := by
      simp [traveling,see,s _ _ n,zeroJ,toC]
    exact ⟨⟨{q},fun p n => t p (by simpa using n)⟩,
        (pointWeight t a ha).trans (pointWeight t b hb).symm⟩
  | @tick G k _ ih =>
    have u : traveling (tickSecond (k+1) G) = cTick (k+1) (traveling G) := by
      unfold traveling
      rw [tickReads]
      rfl
    rw [u]
    refine ⟨finiteTick _ ih.1 _,?_⟩
    rw [tickLaw _ _ ih.1,tickLaw _ _ ih.1,stepWeight _ ha,stepWeight _ hb,ih.2]

end

end Seeker.Mark216
