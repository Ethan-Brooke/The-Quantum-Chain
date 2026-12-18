/-
APF Foundation Ledger — private research, Seeker 267
name: APFSeeker_the_actual_reference_gives_a_half_twisted_product_exactly_on_the_designated_approach
title: The two lap input has the exact half twisted product form from the unturned phase while the other input cannot have that form
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, record 200, APFOne, Reference252, Home263 and Order264.
statement: The two lap input has the exact half twisted product form from the unturned phase while the other input cannot have that form. Supplied original world and source. The source and native timing choices are supplied.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_opposed_projection_of_the_half_twisted_product_and_its_rotated_value
import Theorems.Thm_APFSeeker_both_ordinary_incoming_pairs_have_both_exchange_parts
import Theorems.Thm_APFSeeker_the_full_home_pair_returns_before_any_projection_by_the_writer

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

open APFPaper6.TwoWays (pairOf)
open APFSib.Exclusion (headTurn)

/-- Use the very same two signs on both components of the first frame.
This is a factorization of an existing number, not a new launch. -/
theorem fromRaw (r : D) :
    let u := output r
    let f : Num4 := ⟨u.1,u.2,u.1,u.2⟩
    let c := (64*u.2,64*u.1)
    arrival r true = joint c (pairOf f (headTurn f)) ∧
    (f.r * (headTurn f).y - f.y * (headTurn f).r = 2) ∧
    (f.r * (headTurn f).r + f.x * (headTurn f).x +
      f.y * (headTurn f).y + f.z * (headTurn f).z = 0) := by
  rcases r with ⟨a,b⟩
  cases a <;> cases b <;> decide

theorem notBand (r : D) (c : ℤ × ℤ) (f : Num4) :
    arrival r false ≠ joint c (pairOf f (headTurn f)) := by
  have nonzero : (arrival r false).1.r + (arrival r false).2.y ≠ 0 ∨
      (arrival r false).1.x + (arrival r false).2.z ≠ 0 := by
    rcases r with ⟨a,b⟩
    cases a <;> cases b <;> decide
  intro h
  rw [h] at nonzero
  exact nonzero.elim (fun e => e (zeroTrace c f).1) (fun e => e (zeroTrace c f).2)

theorem bandIff (m : Memory) (t : Bool) :
    (∃ (c : ℤ × ℤ) (f : Num4),
      here (incoming m t false) = joint c (pairOf f (headTurn f))) ↔ t = true := by
  have h : here (incoming m t false) = arrival (reference m) t := beforeWrite m t false
  rw [h]
  cases t
  · constructor
    · rintro ⟨c,f,e⟩
      exact False.elim (notBand _ _ _ e)
    · intro e
      cases e
  · exact iff_of_true ⟨_,_,(fromRaw (reference m)).1⟩ rfl

end Seeker.Raw267
