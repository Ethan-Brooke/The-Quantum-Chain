/-
APF Foundation Ledger — private research, Seeker 217
name: APFSeeker_the_counterfactual_sign_choices_have_one_common_start_and_opposite_make_guards
title: At spacing three a second way make guard distinguishes the counted sign from constant plus after a common first contact
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 2 Foundational Gauge Program v2.14, Seeker 097, 215 and 216, Sib 523.
statement: At spacing three a second way make guard distinguishes the counted sign from constant plus after a common first contact. Link data are supplied at launch. The two interpretations of the word are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_one_local_positive_guard_tells_the_counted_sign_from_the_uniform_sign
import Theorems.Thm_APFSeeker_the_constant_sign_cancels_the_positive_part_of_row_one
import Theorems.Thm_APFSeeker_the_constant_sign_cancels_the_positive_part_of_row_two

set_option autoImplicit false

namespace Seeker.Link217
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
open Seeker.Mark216
open APFOne.Quarter (LinksQ StQ actQO runsQO stepQO InClassQO)
open APFOne.TurnWriter (writer writeServe)
open APFPaper6.TwoWaysGrid (onlyAtJ gainPair)
open APFPaper6.MarkGrid (ahead behind tickField)
open APFSib.Links (tickSecondThrough tickThrough trueFrom iPow iTurn)
open Seeker.Coupling (put cutQ twiceQ passage trial motion)
open Seeker.Derivation (flat flatFinish flatWrite sameWord)
open Seeker.Pair083 (named83)
open Seeker.Return (satisfies)
noncomputable section

theorem equalFirst :
    placedKnock (cube 3) (fly (fly impulse)) = uniform (fly (fly impulse)) := by
  have g : (endpoint 2).1.2 = fly (fly impulse) := by
    change fly (fly served.1.2) = _
    rw [ground]
  rw [← g]
  funext p q
  by_cases c : cube 3 q = true
  · by_cases s : q = site
    · subst q
      rw [placedKnock,uniform,if_pos c,if_pos c]
      have u (z : Num4) : siteKnock site z = positive z := by
        change RoundWalk.scaleN 1 (positive z) = _
        simp [RoundWalk.scaleN]
      rw [u,u]
    have h : flight 2 p q = 0 := by
      by_cases hp : p = site
      · subst p
        by_contra non
        exact s (onlyHome (by decide : 3 ≤ 3) (by decide : 2 ≤ 2) (inBox 2 q non) c)
      exact heldHere 2 p q hp
    change see (endpoint 2).1.2 p q = 0 at h
    have z : (endpoint 2).1.2 p q = zeroJ := by
      apply Prod.ext
      · apply faceInj
        exact (congrArg Prod.fst h).trans (by norm_num [zeroJ,toC]; rfl)
      · apply faceInj
        exact (congrArg Prod.snd h).trans (by norm_num [zeroJ,toC]; rfl)
    rw [placedKnock,uniform,if_pos c,if_pos c,z]
    simp [siteKnock,positive,RoundWalk.scaleN,RoundWalk.sigX,iTurn,turnInPlace,qmul,zeroJ]
  rw [placedKnock,uniform,if_neg c,if_neg c]

theorem awayFirst (b : Bool) (p : V3) (n : p ≠ site) (q : V3) :
    afterFour b p q = zeroJ := by
  have t (k : Fin 3) {F : JField} (e : ∀ r, F p r = zeroJ) (v : V3) :
      tickSecond k F p v = zeroJ := by
    simp only [tickSecond,tickField,e]
    rfl
  have r (F : JField) (e : ∀ v, F p v = zeroJ) : ∀ v, fly F p v = zeroJ :=
    t 0 (t 2 (t 1 e))
  have g := r impulse (fun v => by simp [impulse,onlyAtJ,n])
  have z := r (fly impulse) g
  have k : ∀ v, meeting p v = zeroJ := by
    apply r
    intro v
    rw [placedKnock,z]
    simp [siteKnock,RoundWalk.scaleN,RoundWalk.sigX,iTurn,turnInPlace,qmul,zeroJ]
  apply t 1
  apply r
  intro v
  cases b <;> simp [contact,uniform,placedKnock,k,positive,siteKnock,RoundWalk.scaleN,
    RoundWalk.sigX,iTurn,turnInPlace,qmul,zeroJ]

theorem whichSign (b : Bool) :
    TwoWaysGrid.openSecondAt inspectAt true (afterFour b) ↔ b = true := by
  constructor
  · rintro ⟨p,h⟩
    by_cases e : p = site
    · subst p
      cases b
      · have z : TwoWays.gainSecond true (afterFour false site inspectAt) = zeroJ :=
          Prod.ext uniformFirst uniformSecond
        simp only [TwoWays.gainSecond,MarkWorld.partOn,zeroJ,Prod.mk.injEq,Num4.mk.injEq] at z
        obtain ⟨⟨u,v⟩,⟨w,k⟩⟩ := z
        simp [TwoWays.secondOpen,MarkWorld.SideOpen,u,v,w,k] at h
      · rfl
    rw [awayFirst b p e] at h
    simp [TwoWays.secondOpen,MarkWorld.SideOpen,zeroJ] at h
  · rintro rfl
    refine ⟨site,Or.inl (Or.inr ?_)⟩
    rw [countedSample]
    decide

end

end Seeker.Link217
