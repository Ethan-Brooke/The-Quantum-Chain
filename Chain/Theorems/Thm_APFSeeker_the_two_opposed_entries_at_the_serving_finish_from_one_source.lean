/-
APF Foundation Ledger — private research, Seeker 265
name: APFSeeker_the_two_opposed_entries_at_the_serving_finish_from_one_source
title: The two serving finishes have literal opposed entries determined by the same held heading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, APFOne, Fork240, Source242, Home263 and Order264.
statement: The two serving finishes have literal opposed entries determined by the same held heading. Supplied original world and source. The source and the two approach lengths are given.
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

open Seeker.Contact249 (headRead output)
open Seeker.Origin248 (entrance)
open Seeker.Fork240 (raw)
open Seeker.RingTest (D)

theorem shapes (m : Memory) :
    let h := output (headRead (entrance m true))
    (finish m true).1.2 = onlyAtJ site site (joint h (raw 128 0 (-128) 0)) ∧
    (finish m false).1.2 = onlyAtJ site site (joint h (raw (-192) 96 64 32)) := by
  intro h
  have p := Arrival255.coefficients m
  unfold finish
  rw [Home263.wholeField,Home263.wholeField]
  unfold Home263.home Home263.target
  rw [p.1,p.2]
  constructor <;> unfold Home263.outputField Fork240.seed <;>
    apply congrArg (onlyAtJ site site) <;> apply Prod.ext <;> apply Num4.ext <;>
    simp [h,Home263.returnRows,joint,num,cmul,raw] <;> ring

theorem combine (r u v : ℤ × ℤ) (a b c : Joint2)
    (h : joint r a = jadd (joint u b) (joint v c)) :
    field r (onlyAtJ site site a) =
      addField (field u (onlyAtJ site site b)) (field v (onlyAtJ site site c)) := by
  rw [← CornerScalar.localized,← CornerScalar.localized,← CornerScalar.localized,h]
  funext p q
  by_cases e : p = site ∧ q = site <;>
    simp [addField,onlyAtJ,e,jadd,nadd,zeroJ]

end Seeker.Next265
