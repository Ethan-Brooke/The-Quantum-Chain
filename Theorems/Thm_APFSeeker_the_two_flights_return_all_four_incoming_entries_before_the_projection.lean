/-
APF Foundation Ledger — private research, Seeker 267
name: APFSeeker_the_two_flights_return_all_four_incoming_entries_before_the_projection
title: Two full flights multiply all four entries of a home input by minus four i before the writer acts
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, record 200, APFOne, Reference252, Home263 and Order264.
statement: Two full flights multiply all four entries of a home input by minus four i before the writer acts. Supplied original world and source. The source and native timing choices are supplied.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoExchangeSignsBeforeTheOriginalWrite

set_option autoImplicit false

namespace Seeker.Raw267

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
open APFOne.LoadedInlet (fly)
open APFPaper6.TwoWaysGrid (gainPair)
open Seeker.Home263 (home)
open Seeker.Match128 (six)
open Seeker.Reference252 (localRing current unturned)
open Seeker.Contact249 (output headRead)
open Seeker.Origin248 (entrance)
open Seeker.RingTest (D J)

open Seeker.Home100 (scaleLap additiveTick opposedBasis)

theorem add (a b : Joint2) : echo (jadd a b) = jadd (echo a) (echo b) := by
  have e : onlyAtJ site site (jadd a b) =
      addField (onlyAtJ site site a) (onlyAtJ site site b) := by
    funext p q
    by_cases h : p = site ∧ q = site <;> simp [onlyAtJ,h,addField,jadd,zeroJ,nadd]
  unfold echo
  rw [e]
  simp only [fly,additiveTick]
  rfl

theorem scaled (c : ℤ × ℤ) (j : Joint2) : echo (joint c j) = joint c (echo j) := by
  unfold echo
  rw [CornerScalar.localized,scaleLap,scaleLap]
  rfl

theorem returnAll (j : Joint2) : echo j = joint (0,-4) j := by
  let a : Joint2 := (⟨1,0,0,0⟩,⟨0,0,0,0⟩)
  let d : Joint2 := (⟨0,0,0,0⟩,⟨0,0,1,0⟩)
  have ha : echo a = joint (0,-4) a := by decide +kernel
  have hd : echo d = joint (0,-4) d := by decide +kernel
  have h (b : Bool) : echo (opposedBasis b) = joint (0,-4) (opposedBasis b) := by
    cases b <;> decide +kernel
  have parts : j = jadd (joint (j.1.r,j.1.x) a)
      (jadd (joint (j.1.y,j.1.z) (opposedBasis false))
        (jadd (joint (j.2.r,j.2.x) (opposedBasis true)) (joint (j.2.y,j.2.z) d))) := by
    apply Prod.ext <;> apply Num4.ext <;> simp [jadd,nadd,joint,num,cmul,a,d,opposedBasis]
  conv => lhs; arg 1; rw [parts]
  rw [add,add,add,scaled,scaled,scaled,scaled,ha,h,h,hd]
  apply Prod.ext <;> apply Num4.ext <;>
    simp [jadd,nadd,joint,num,cmul,a,d,opposedBasis] <;> ring

end Seeker.Raw267
