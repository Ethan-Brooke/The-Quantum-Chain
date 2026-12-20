/-
APF Foundation Ledger — private research, Seeker 266
name: APFSeeker_the_other_approach_contains_both_exchange_parts_and_its_odd_part_is_the_old_pair
title: Both exchange parts survive on the other actual approach
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, APFOne, Fork240, Source242, Home263 and Order264.
statement: The three lap approach is mixed and no image of a pure exchange joint by a map preserving both signs. The original histories are supplied.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_opposed_entries_at_the_serving_finish_from_one_source

set_option autoImplicit false

namespace Seeker.Parts266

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

open Seeker.Next265 (finish shapes)

theorem components (d : D) :
    let h := output d
    let a := joint h (raw 128 0 (-128) 0)
    let b := joint h (raw (-192) 96 64 32)
    swapJ a = joint (-1,0) a ∧
    swapJ b ≠ b ∧ swapJ b ≠ joint (-1,0) b ∧
    jadd b (swapJ b) = joint h (raw (-128) 128 (-128) 128) ∧
    joint (2,0) (jadd b (joint (-1,0) (swapJ b))) = joint (-4,1) a := by
  rcases d with ⟨e,f⟩
  cases e <;> cases f <;> decide

theorem actual (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (i : Bool) :
    let a := (finish m true).1.2 site site
    let b := (finish m false).1.2 site site
    let h := output (headRead (entrance m true))
    (∀ t, InClass C gTwo (src m) ⟨gTwo,cornerPath m i t⟩ ∧
      history C hr (src m) (cornerPath m i t) (finish m t) keys 3 ∧
      InClass C gTwo (start m t false) sameWord.val ∧
      sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
      (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site)) ∧
    swapJ a = joint (-1,0) a ∧
    swapJ b ≠ b ∧ swapJ b ≠ joint (-1,0) b ∧
    jadd b (swapJ b) = joint h (raw (-128) 128 (-128) 128) ∧
    joint (2,0) (jadd b (joint (-1,0) (swapJ b))) = joint (-4,1) a := by
  intro a b h
  constructor
  · intro t
    obtain ⟨o,p,_,_,ad,_,_,_,_,f,ok,_⟩ := Order264.independent C hc hr m i t
    exact ⟨ok,f,ad,p,o⟩
  · unfold a b
    rw [(shapes m).1,(shapes m).2]
    simp only [onlyAtJ]
    exact components (headRead (entrance m true))

/-- Applies to a map for which the two sign preservation laws hold.
The premise about its input is explicit. No new native word is supplied. -/
theorem obstruction (m : Memory) (F : Joint2 → Joint2)
    (even : ∀ x, swapJ x = x → swapJ (F x) = F x)
    (odd : ∀ x, swapJ x = joint (-1,0) x → swapJ (F x) = joint (-1,0) (F x))
    (x : Joint2) (pure : swapJ x = x ∨ swapJ x = joint (-1,0) x) :
    F x ≠ (finish m false).1.2 site site := by
  intro eq
  have e := pure.imp (even x) (odd x)
  rw [eq,(shapes m).2,onlyAtJ,if_pos (show site = site ∧ site = site from ⟨rfl,rfl⟩)] at e
  have k := (components (headRead (entrance m true))).2
  exact e.elim k.1 k.2.1

end Seeker.Parts266
