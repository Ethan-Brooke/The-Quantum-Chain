/-
APF Foundation Ledger — private research, Seeker 267
name: APFSeeker_both_ordinary_incoming_pairs_have_both_exchange_parts
title: The input is mixed for every raw reference and only the two lap writer projects a definite exchange sign
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, record 200, APFOne, Reference252, Home263 and Order264.
statement: The input is mixed for every raw reference and only the two lap writer projects a definite exchange sign. Supplied original world and source. The source and native timing choices are supplied.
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

open Seeker.Fork240 (raw)

theorem matrix (r : D) (t : Bool) :
    let h := output (J r)
    let a : Joint2 := (⟨-128,0,128,0⟩,⟨-128,0,128,0⟩)
    let b : Joint2 := (⟨-192,96,-192,96⟩,⟨64,32,64,32⟩)
    arrival r t = joint h (if t then a else b) := by
  rcases r with ⟨u,v⟩
  cases t <;> cases u <;> cases v <;> decide

theorem rawMixed (r : D) (t : Bool) :
    ¬ definite (rows r t) ∧ ¬ definite (arrival r t) := by
  rcases r with ⟨u,v⟩
  unfold definite
  cases t <;> cases u <;> cases v <;> decide

theorem projected (r : D) (t : Bool) :
    let p := gainPair false (arrival r t)
    p ≠ zeroJ ∧ swapJ p ≠ p ∧
      (swapJ p = joint (-1,0) p ↔ t = true) ∧ (definite p ↔ t = true) := by
  rcases r with ⟨u,v⟩
  dsimp only
  unfold definite
  cases t <;> cases u <;> cases v <;> decide

theorem diagonal {F : JField} (h : fieldSign F) : definite (F site site) :=
  h.imp (fun a => a site site) (fun a => a site site)

theorem localized (j : Joint2) :
    fieldSign (onlyAtJ site site j) ↔ definite j := by
  constructor
  · intro h
    have t := diagonal h
    rw [onlyAtJ,if_pos ⟨rfl,rfl⟩] at t
    exact t
  · rintro (k|k)
    · left
      intro p q
      by_cases h : p = site ∧ q = site
      · obtain ⟨rfl,rfl⟩ := h
        rw [onlyAtJ,if_pos ⟨rfl,rfl⟩]
        exact k
      · have r : ¬ (q = site ∧ p = site) := fun e => h e.symm
        simp only [onlyAtJ,if_neg h,if_neg r]
        rfl
    · right
      intro p q
      by_cases h : p = site ∧ q = site
      · obtain ⟨rfl,rfl⟩ := h
        rw [onlyAtJ,if_pos ⟨rfl,rfl⟩]
        exact k
      · have r : ¬ (q = site ∧ p = site) := fun e => h e.symm
        simp only [onlyAtJ,if_neg h,if_neg r]
        decide

end Seeker.Raw267
