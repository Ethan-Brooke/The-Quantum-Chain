/-
APF Foundation Ledger — private research, Seeker 272
name: APFSeeker_the_two_actual_outputs_differ_by_the_mixed_field_at_both_cuts
title: The two actual written and finished fields satisfy the comparison at clock zero
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Before117, Source241, Remainder269 and Witness271.
statement: The two actual written and finished fields satisfy the comparison at clock zero. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheSecondWayReflectionWithAQuarterTurnAndThePermittedContacts

set_option autoImplicit false

namespace Seeker.Contact272

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond swapJ gainPair)
open APFPaper6.MarkGrid (tickField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Return (satisfies cls)
open Seeker.Before117 (mirror spin reflectAt reflectTick)
open Seeker.Source241 (written)
open Seeker.Fork240 (ready history)
open Seeker.Arrival255 (src)
open Seeker.Past245 (W)
open Seeker.Witness271 (four five slot atGate matched)

open Seeker.Fork240 (seed raw)
open Seeker.Home263 (outputField)
open Seeker.Raw267 (reference)
open Seeker.Witness271 (back inlet serves sameKept)

theorem onSeed (a b c d : ℤ) :
    mix 0 (seed a b c d) = seed (a+b) (b-a) (c-d) (d+c) := by
  funext p q
  have mir : mirror q = site ↔ q = site := by simp [site,mirror,V3.ext_iff]
  by_cases e : p = site ∧ q = site <;>
    simp [mix,blend,reflectAt,spin,plusI,seed,onlyAtJ,mir,show mirror site = site from rfl,e,raw,zeroJ]
  ring

theorem twoInputs (r : RingTest.D) :
    mix 0 (outputField (back (inlet r true))) = outputField (back (inlet r false)) := by
  rw [outputField,outputField,onSeed]
  rcases r with ⟨a,b⟩
  cases a <;> cases b <;> rfl

theorem actual (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) :
    let x := atGate m true
    let y := atGate m false
    related (g:=gTwo) 0 (written x) (written y) ∧
    related (g:=gTwo) 0 (ready x) (ready y) := by
  intro x y
  obtain ⟨_,_,_,a,b⟩ := serves C hc hr m true
  obtain ⟨_,_,_,u,v⟩ := serves C hc hr m false
  obtain ⟨d,e,f,g⟩ := sameKept m
  refine ⟨⟨d.symm,e.symm,?_⟩,⟨f.symm,g.symm,?_⟩⟩
  · exact (congrArg (mix 0) a).trans ((twoInputs (reference m)).trans u.symm)
  · exact (congrArg (mix 0) b).trans ((twoInputs (reference m)).trans v.symm)

end Seeker.Contact272
