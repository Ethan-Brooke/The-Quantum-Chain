/-
APF Foundation Ledger — private research, Seeker 265
name: APFSeeker_way_and_pair_acquisition_are_additive_and_cannot_start_on_two_dark_inputs
title: An open projection on a sum needs an open input and projects the sum linearly
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, APFOne, Fork240, Source242, Home263 and Order264.
statement: An open projection on a sum needs an open input and projects the sum linearly. Supplied original world and source. The source and the two approach lengths are given.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_SummingTwoFieldsAtACommonNativeWord

set_option autoImplicit false

namespace Seeker.Next265

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 jadd cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond gainPair swapJ)
open APFOne.CornerScalar (joint field num state)
open APFOne.WriterBoundary (addField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.Fork240 (history ready)
open Seeker.Source241 (written)
open Seeker.Arrival255 (src)
open Seeker.Home263 (start)
open Seeker.Order264 (cornerPath)
open Seeker.Return (satisfies cls)

open APFPaper6.TwoWaysGrid (madeF madeFirstF madeSecondF openAt pairOpen madePairF)

theorem first (s : Bool) (j k : Joint2) (h : TwoWays.firstOpen s (jadd j k)) :
    TwoWays.firstOpen s j ∨ TwoWays.firstOpen s k := by
  by_contra! q
  cases s <;> simp [TwoWays.firstOpen,jadd,nadd,Num4.ext_iff] at q h <;> omega

theorem second (s : Bool) (j k : Joint2) (h : TwoWays.secondOpen s (jadd j k)) :
    TwoWays.secondOpen s j ∨ TwoWays.secondOpen s k := by
  by_contra! q
  cases s <;> simp [TwoWays.secondOpen,MarkWorld.SideOpen,jadd,nadd] at q h <;> omega

theorem way (F G : JField) (w : Bool) (p : V3) (s : Bool) :
    openAt w p s (addField F G) → openAt w p s F ∨ openAt w p s G := by
  cases w
  · rintro ⟨a,h⟩
    exact (second s (F a p) (G a p) h).imp (fun t => ⟨a,t⟩) (fun t => ⟨a,t⟩)
  · rintro ⟨b,h⟩
    exact (first s (F p b) (G p b) h).imp (fun t => ⟨b,t⟩) (fun t => ⟨b,t⟩)

theorem both (j k : Joint2) (s : Bool) (h : pairOpen s (jadd j k)) :
    pairOpen s j ∨ pairOpen s k := by
  by_contra! q
  cases s <;> simp [pairOpen,gainPair,jadd,nadd,zeroJ] at q h <;> omega

theorem wayAdd (F G : JField) (w : Bool) (p : V3) (s : Bool) :
    madeF w p s (addField F G) = addField (madeF w p s F) (madeF w p s G) := by
  funext a b
  cases w <;> cases s <;> by_cases u : a=p <;> by_cases v : b=p <;>
    simp [madeF,madeFirstF,madeSecondF,u,v,TwoWays.gainFirst,TwoWays.gainSecond,
      MarkWorld.partOn,addField,jadd,nadd,zeroJ]

theorem pairAdd (F G : JField) (p : V3) (s : Bool) :
    madePairF p s (addField F G) =
      addField (madePairF p s F) (madePairF p s G) := by
  funext a b
  cases s <;> by_cases g : a=p ∧ b=p <;>
    simp [madePairF,onlyAtJ,gainPair,g,addField,jadd,nadd,zeroJ]

end Seeker.Next265
