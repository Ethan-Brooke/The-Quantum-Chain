/-
APF Foundation Ledger — private research, Seeker 216
name: APFSeeker_a_signed_knock_at_any_set_of_places_preserves_the_position_phase_rule
title: Even an extra signed exchange at arbitrary places preserves the invariant of the original field
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, original held ring 132 and 150, Seeker 213 and 215, Sib 510 and 523.
statement: Even an extra signed exchange at arbitrary places preserves the invariant of the original field. The word schedule is chosen. A computed site operation has no execution claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTimedRingAndTheTwoReadingsOfTheSignedKnock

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

theorem rowStep (p : V3) (c : ℂ) (v : Num4) (h : rowLaw c v) :
    rowLaw c (siteKnock p v) := by
  have e : toC (siteKnock p v) =
      (((coef 1 p : ℤ) : ℂ) * I * (toC v).2, ((coef 1 p : ℤ) : ℂ) * I * (toC v).1) := by
    rw [siteKnock,APFSib.KnockStep.the_knock_after_the_third_map_is_i_times_the_exchange_of_the_parts]
    apply Prod.ext <;> simp only [RoundWalk.scaleN,toC,Int.cast_neg,Int.cast_mul]
    · linear_combination -((coef 1 p : ℤ):ℂ) * (v.z:ℂ) * I_sq
    · linear_combination -((coef 1 p : ℤ):ℂ) * (v.x:ℂ) * I_sq
  rw [rowLaw,e]
  simp only [map_mul,map_intCast,conj_I,h.1,h.2]
  constructor <;> ring

theorem placed (mask : V3 → Bool) (F : JField) (h : native F) :
    native (placedKnock mask F) := by
  obtain ⟨⟨S,fin⟩,c,u,t⟩ := h
  refine ⟨⟨S,?_⟩,c,u,?_⟩
  · intro p q e
    unfold placedKnock
    rw [fin p q e]
    split
    · simp [siteKnock,APFSib.KnockStep.the_knock_after_the_third_map_is_i_times_the_exchange_of_the_parts,
            zeroJ,RoundWalk.scaleN]
    · rfl
  · intro p q
    unfold placedKnock
    split
    · exact ⟨rowStep q _ _ (t p q).1,rowStep q _ _ (t p q).2⟩
    · exact t p q

theorem separate {g : Ctx} (z : St g) (h : native z.1.2)
    (y x d : ℂ) (hy : y ≠ 0)
    (a : reading mode (sampleRow z) = (y,x))
    (b : reading (shifted mode) (sampleRow z) = (-(d*y),d*x)) :
    (Real.sqrt 3:ℂ)*x ≠ (2-I)*y := by
  obtain ⟨c,_,e,f⟩ := parts z h
  rw [a,b] at e f
  simp only [mul_neg,neg_mul,map_neg,sub_neg_eq_add,← sub_eq_add_neg,← mul_assoc] at e f
  intro r
  exact hy (excludeLine (c := c*d) f e r)

theorem extraStillFails {g k : Ctx} {z : St g} {w : St k}
    (u : Word Fr gTwo g) (v : Word Fr g k)
    (e : Executes step u served z) (mask : V3 → Bool)
    (f : Executes step v ((z.1.1,placedKnock mask z.1.2),z.2) w) :
    ∀ a : ℂ, a ≠ 0 → ¬ Return215.test (actual true 2) (sampleRow w) a :=
  noRay w (follow v f (placed mask _ (afterService u e)))

end

end Seeker.Mark216
