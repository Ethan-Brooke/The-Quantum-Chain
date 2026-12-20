/-
APF Foundation Ledger — private research, Seeker 242
name: APFSeeker_both_individual_and_joint_tests_have_the_same_guards_and_keep_the_conjugation
title: Both kinds of grid acquisition preserve the correspondence and the actual make guards
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, FirstPairRecord and Seeker 241.
statement: Both kinds of grid acquisition preserve the correspondence and the actual make guards. The original world and its typed words are supplied.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheAlternatingConjugationOnTheTwoIncomingWays

set_option autoImplicit false

namespace Seeker.Source242

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ gainPair tickFirst tickSecond swapJ openAt openSecondAt)
open APFPaper6.TwoWays (Joint2 pairOf)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay SideOpen)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut zeroGain)
open Seeker.Coupling (height)
open Seeker.Fork240 Seeker.Source241

open APFPaper6.TwoWaysGrid (openFirstAt openPairAt pairOpen madeF madeFirstF madeSecondF madePairF)

theorem pointFirst (b s : Bool) (J : Joint2) :
    TwoWays.firstOpen s (bar b J) ↔ TwoWays.firstOpen s J := by
  cases b <;> cases s <;> simp [TwoWays.firstOpen,bar,Num4.ext_iff]

theorem pointSecond (b s : Bool) (J : Joint2) :
    TwoWays.secondOpen s (bar b J) ↔ TwoWays.secondOpen s J := by
  cases b <;> cases s <;> simp [TwoWays.secondOpen,SideOpen,bar]

theorem pointPair (b s : Bool) (J : Joint2) :
    gainPair s (bar b J) = bar b (gainPair s J) ∧
    (pairOpen s (bar b J) ↔ pairOpen s J) := by
  cases b <;> cases s <;> simp [pairOpen,bar,zeroJ,gainPair,Prod.ext_iff,Num4.ext_iff]

theorem allowed (d : ℤ) (F : JField) (w s : Bool) (p : V3) :
    openAt w p s (conjugate d F) ↔ openAt w p s F := by
  cases w
  · exact exists_congr fun _ => pointSecond _ _ _
  · exact exists_congr fun _ => pointFirst _ _ _

theorem wayGain (d : ℤ) (F : JField) (w s : Bool) (p : V3) :
    madeF w p s (conjugate d F) = conjugate d (madeF w p s F) := by
  funext a b
  cases w
  · by_cases h : b = p
    · subst b
      simp only [madeF,madeSecondF,conjugate,if_true]
      cases stripe d a p <;> cases s <;> simp [bar,TwoWays.gainSecond,MarkWorld.partOn]
    · simp [madeF,madeSecondF,conjugate,h,bar,zeroJ]
  · by_cases h : a = p
    · subst a
      simp only [madeF,madeFirstF,conjugate,if_true]
      cases stripe d p b <;> cases s <;> simp [bar,TwoWays.gainFirst]
    · simp [madeF,madeFirstF,conjugate,h,bar,zeroJ]

theorem pairGain (d : ℤ) (F : JField) (s : Bool) (p : V3) :
    madePairF p s (conjugate d F) = conjugate d (madePairF p s F) := by
  funext a b
  by_cases h : a = p ∧ b = p
  · obtain ⟨ha,hb⟩ := h
    subst a b
    simpa only [madePairF,onlyAtJ,conjugate,and_self,if_true] using
      (pointPair (stripe d p p) s (F p p)).1
  · simp [madePairF,onlyAtJ,h,conjugate,bar,zeroJ]

end Seeker.Source242
