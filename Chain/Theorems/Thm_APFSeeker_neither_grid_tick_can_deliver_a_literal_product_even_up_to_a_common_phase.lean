/-
APF Foundation Ledger — private research, Seeker 241
name: APFSeeker_neither_grid_tick_can_deliver_a_literal_product_even_up_to_a_common_phase
title: An isolated unit cannot be the last output of a grid tick on either way
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, FirstPairRecord, Homes223 and Seeker 240.
statement: An isolated unit cannot be the last output of a grid tick on either way. The world and its designated carrier are supplied.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheFourCommonPhasesOfALiteralProductLaunch

set_option autoImplicit false

namespace Seeker.Source241

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ gainPair)
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut zeroGain)
open Seeker.Fork240

open APFPaper6.MarkGrid (tickField behind ahead)
open APFPaper6.TwoWaysGrid (tickFirst tickSecond swapJ)
open APFOne.CornerScalar (field joint num)

/-- At a one-cell product the first complex entry is a Gaussian unit. -/
theorem shape {i j : Bool} {F : JField} (h : orbit i j F) :
    unitPhase (F site site).1.r (F site site).1.x ∧
      ∀ p q, (p ≠ site ∨ q ≠ site) → F p q = zeroJ := by
  obtain ⟨a,b,u,rfl⟩ := h
  change unitPhase (field (a,b) (onlyAtJ site site (factors i j)) site site).1.r
      (field (a,b) (onlyAtJ site site (factors i j)) site site).1.x ∧ _
  constructor
  · unfold unitPhase at *
    cases i <;> cases j <;>
      simp [field,joint,num,onlyAtJ,factors,pairOf,TwoWays.cmul] <;> omega
  · intro p q away
    change field (a,b) (onlyAtJ site site (factors i j)) p q = _
    have ne : ¬ (p = site ∧ q = site) := by tauto
    simp [field,joint,num,onlyAtJ,ne,zeroJ,TwoWays.cmul]

/-- The opposite output is two steps away. If it vanishes then both surviving
coordinates are even, in conflict with a unit. No finite support assumption on the input. -/
theorem parity (a : Fin 3) (f : V3 → Num4)
    (h : unitPhase (tickField a f site).r (tickField a f site).x)
    (empty : tickField a f (behind a (behind a site)) = ⟨0,0,0,0⟩) : False := by
  have e : ahead a (behind a (behind a site)) = behind a site := by
    fin_cases a <;> rfl
  have y := congrArg Num4.y empty
  have z := congrArg Num4.z empty
  simp only [unitPhase,tickField,MarkWorld.relay,e] at y z h
  omega

theorem noSecond (i j : Bool) (a : Fin 3) (F : JField) : ¬ orbit i j (tickSecond a F) := by
  intro h
  obtain ⟨u,empty⟩ := shape h
  have diff : behind a (behind a site) ≠ site := by fin_cases a <;> decide
  exact parity a (fun q => (F site q).1) u (congrArg Prod.fst (empty site _ (Or.inr diff)))

theorem noFirst (i j : Bool) (a : Fin 3) (F : JField) : ¬ orbit i j (tickFirst a F) := by
  intro h
  obtain ⟨u,empty⟩ := shape h
  have diff : behind a (behind a site) ≠ site := by fin_cases a <;> decide
  have h₁ := congrArg (fun t => (swapJ t).1) (empty _ site (Or.inl diff))
  exact parity a (fun p => (swapJ (F p site)).1) u h₁

end Seeker.Source241
