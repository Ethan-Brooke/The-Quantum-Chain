/-
APF Foundation Ledger — private research, Seeker 216
name: APFSeeker_real_momentum_shifts_separate_any_two_distinct_positions_of_the_grid
title: A real shift of momentum makes the two characters of any distinct sites opposite
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, original held ring 132 and 150, Seeker 213 and 215, Sib 510 and 523.
statement: A real shift of momentum makes the two characters of any distinct sites opposite. The word schedule is chosen. A computed site operation has no execution claim.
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

theorem shiftAdd (a b : ℝ × ℝ × ℝ) (q : V3) :
    ph (kC 1 (a+b)) q = ph (kC 1 a) q * ph (kC 1 b) q := by
  unfold ph
  rw [← Complex.exp_add]
  congr 1
  simp only [kC,phaseAt,Prod.fst_add,Prod.snd_add,ofReal_add]
  ring

theorem shiftSep (p q : V3) (n : p ≠ q) :
    ∃ a : ℝ × ℝ × ℝ, ph (kC 1 a) p ≠ ph (kC 1 a) q := by
  have choose (x y : ℤ) (h : x ≠ y) :
      ∃ t : ℝ, (t:ℂ)*x - (t:ℂ)*y = Real.pi := by
    have d : (x:ℝ) - (y:ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
    refine ⟨Real.pi / ((x:ℝ) - y),?_⟩
    have e := div_mul_cancel₀ Real.pi d
    rw [mul_sub] at e
    exact_mod_cast e
  have find : ∃ a : ℝ × ℝ × ℝ, phaseAt (kC 1 a) q - phaseAt (kC 1 a) p = Real.pi := by
    by_cases x : q.x = p.x
    · by_cases y : q.y = p.y
      · have z : q.z ≠ p.z := fun e => n (V3.ext x.symm y.symm e.symm)
        obtain ⟨t,f⟩ := choose _ _ z
        exact ⟨(0,0,t),by simpa [kC,phaseAt] using f⟩
      obtain ⟨t,f⟩ := choose _ _ y
      exact ⟨(0,t,0),by simpa [kC,phaseAt] using f⟩
    obtain ⟨t,f⟩ := choose _ _ x
    exact ⟨(t,0,0),by simpa [kC,phaseAt] using f⟩
  obtain ⟨a,h⟩ := find
  refine ⟨a,?_⟩
  intro e
  have z : ph (kC 1 a) p = -ph (kC 1 a) q := by
    unfold ph
    rw [show -(I * phaseAt (kC 1 a) p) =
      Real.pi * I + -(I * phaseAt (kC 1 a) q) by linear_combination I*h]
    rw [Complex.exp_add,Complex.exp_pi_mul_I,neg_one_mul]
  have v : ph (kC 1 a) q = 0 := by linear_combination (z-e)/2
  exact Complex.exp_ne_zero _ v

end

end Seeker.Mark216
