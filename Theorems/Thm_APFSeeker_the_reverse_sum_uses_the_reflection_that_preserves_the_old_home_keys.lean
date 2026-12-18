/-
APF Foundation Ledger — private research, Seeker 265
name: APFSeeker_the_reverse_sum_uses_the_reflection_that_preserves_the_old_home_keys
title: The other direction uses the first way reflection and preserves only the old address tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, APFOne, Fork240, Source242, Home263 and Order264.
statement: The other direction uses the first way reflection and preserves only the old address tests. Supplied original world and source. The source and the two approach lengths are given.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_opposed_entries_at_the_serving_finish_from_one_source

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

open Seeker.Fork240 (raw reflect)
open Seeker.Before117 (spin mirror)

theorem mirrorAt (a b c d : ℤ) :
    reflect 0 (onlyAtJ site site (raw a b c d)) =
      onlyAtJ site site (raw a b (-c) (-d)) := by
  funext p q
  have mir : mirror p = site ↔ p = site := by simp [mirror,site,V3.ext_iff]
  by_cases h : p = site ∧ q = site <;>
    simp [onlyAtJ,reflect,mir,show mirror site = site from rfl,spin,swapJ,raw,h,zeroJ]

theorem reflectSum (m : Memory) :
    let x := finish m true
    let y := finish m false
    field (4,0) y.1.2 = addField (field (-4,1) x.1.2) (field (-2,2) (flip x).1.2) := by
  intro x y
  change field (4,0) (finish m false).1.2 = addField (field (-4,1)
    (finish m true).1.2) (field (-2,2) (reflect 0 (finish m true).1.2))
  rw [(shapes m).1,(shapes m).2]
  let h := Contact249.output (Contact249.headRead (Origin248.entrance m true))
  have e : joint h (raw 128 0 (-128) 0) =
      raw (128*h.1) (128*h.2) (-128*h.1) (-128*h.2) := by
    apply Prod.ext <;> apply Num4.ext <;> simp [joint,num,cmul,raw] <;> ring
  rw [e,mirrorAt]
  apply combine
  unfold h
  apply Prod.ext <;> apply Num4.ext <;> simp [joint,num,cmul,raw,jadd,nadd] <;> ring

end Seeker.Next265
