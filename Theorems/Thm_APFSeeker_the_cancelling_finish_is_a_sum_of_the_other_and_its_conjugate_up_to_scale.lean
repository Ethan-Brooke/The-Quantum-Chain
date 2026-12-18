/-
APF Foundation Ledger — private research, Seeker 265
name: APFSeeker_the_cancelling_finish_is_a_sum_of_the_other_and_its_conjugate_up_to_scale
title: Alternating conjugation and the noncancelling field together give the cancelling field up to scale
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, APFOne, Fork240, Source242, Home263 and Order264.
statement: Alternating conjugation and the noncancelling field together give the cancelling field up to scale. Supplied original world and source. The source and the two approach lengths are given.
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

open Seeker.Source242 (partner conjugate bar stripe)
open Seeker.Fork240 (raw)
open Seeker.Contact249 (headRead output)
open Seeker.Origin248 (entrance)
open Seeker.RingTest (D)

theorem barred (j : Joint2) :
    conjugate 0 (onlyAtJ site site j) = onlyAtJ site site (bar true j) := by
  funext p q
  by_cases h : p = site ∧ q = site
  · obtain ⟨rfl,rfl⟩ := h
    simp only [conjugate,onlyAtJ]
    rfl
  · simp [conjugate,onlyAtJ,h,bar,zeroJ]

theorem point (d : D) :
    let h := output d
    let a := joint h (raw 128 0 (-128) 0)
    let b := joint h (raw (-192) 96 64 32)
    ∃ z : ℤ × ℤ, z ≠ (0,0) ∧
      joint (3,0) a = jadd (joint (-2,2) b) (joint z (bar true b)) := by
  intro h a b
  refine ⟨if d.1 = d.2 then (2,-2) else (-2,2),by split <;> decide,?_⟩
  rcases d with ⟨e,f⟩
  cases e <;> cases f <;> rfl

theorem conjugateSum (m : Memory) :
    let x := finish m true
    let y := finish m false
    ∃ z : ℤ × ℤ, z ≠ (0,0) ∧ field (3,0) x.1.2 =
       addField (field (-2,2) y.1.2) (field z (partner 0 y).1.2) := by
  intro x y
  obtain ⟨z,nz,e⟩ := point (headRead (entrance m true))
  refine ⟨z,nz,?_⟩
  change field (3,0) (finish m true).1.2 = addField (field (-2,2)
    (finish m false).1.2) (field z (conjugate 0 (finish m false).1.2))
  rw [(shapes m).1,(shapes m).2,barred]
  exact combine _ _ _ _ _ _ e

end Seeker.Next265
