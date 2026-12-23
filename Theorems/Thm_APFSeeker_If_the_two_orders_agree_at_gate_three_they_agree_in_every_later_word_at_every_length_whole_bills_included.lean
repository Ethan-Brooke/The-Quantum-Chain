/-
name: APFSeeker_If_the_two_orders_agree_at_gate_three_they_agree_in_every_later_word_at_every_length_whole_bills_included
title: If the two orders agree at gate three they agree in every later word at every length, whole bills included
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 362 (Closet seeker/362), 22 December 2026; research, carried under record 196. It rests on APF SEO's studies, which are carried
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. transfer, grid, determine, bank_agreement: what it takes to be alike in every word.
 2. complete, all_future_test: one question settles all.
note: On the original serving trial. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TwoWordsWithTheSamePaidFutures
import Theorems.Thm_APFSeeker_On_the_paid_service_the_question_at_gate_three_after_each_of_the_two_orders_at_the_whole_bill_of_three_tells_whether_the_crossing_was_safe
import Definitions.Def_APFSeeker_TheQuestionAtGateThreeOfTheSecondRingAndTheTwoOrdersAsWires

set_option autoImplicit false

namespace Blank362

open CausalOrder

open LawsOfForm APFPaper1.Continuation APFOne

open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf knockSecondWire)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Domain089 (context89 afterService89 serveThenSettle89)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open APFPaper5.K1.SideAndRing (held)

open APFOne.TurnWriter

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Pair083 (named83)

open Seeker.Price086 (bill86)

open Seeker.Knock132 Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Meet317

open APFBuilder.OccupantRebuilt (ringsOf ofMarks)

open RawRotation (PairState)

open WireCheck (tracks raw raw_out)

open ReentryStudy OwnMotion ServedStudy CompletionStudy

open APFSib.E4AsWritten (TurnsSome)

open APFPaper5.K1.SideAndRing (knock St)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

theorem transfer {v : Local} {t : Room} (p : paid C hr x w s) (r : paid C hr x v t)
    (e : ReturnTest.agrees s t) : sameFutures C x w v := by
  intro k q
  rw [p.2.2.2.2.2 q,r.2.2.2.2.2 q]
  have a := ReturnTest.agree_gives_same_profile C s t e
  have small (h : calibration gTwo (keys ∪ charge q) ≤ cap C gTwo) :
      calibration gTwo (charge q) ≤ cap C gTwo :=
    le_trans (Nat.cast_le.mpr (Finset.card_le_card Finset.subset_union_right)) h
  constructor
  · rintro ⟨b,f⟩
    have j : InClass C gTwo s ⟨k,q⟩ := ⟨b,small f⟩
    rw [a] at j
    exact ⟨j.1,f⟩
  · rintro ⟨b,f⟩
    have j : InClass C gTwo t ⟨k,q⟩ := ⟨b,small f⟩
    rw [← a] at j
    exact ⟨j.1,f⟩

theorem grid (s : Room) (l : List Lead) : (actW s l).1 = s.1 := by
  induction l generalizing s with
  | nil => rfl
  | cons f l ih => exact ih (runAt (gate f) s)

theorem determine {a b : St} (u : held a) (v : held b)
    (d : a.1 = b.1) (c : a.2 3 = b.2 3) : a = b := by
  revert d c
  rcases OwnMotion.four a u with rfl|rfl|rfl|rfl <;>
    rcases OwnMotion.four b v with rfl|rfl|rfl|rfl <;> decide

theorem bank_agreement {v : Local} {t : Room} (p : paid C hr x w s) (r : paid C hr x v t)
    (g : s.1 = t.1) (a : bank s.2 0 = bank t.2 0) (b : bank s.2 1 = bank t.2 1) :
    ReturnTest.agrees s t := by
  refine ⟨g,fun i => (p.2.2.1.2.1 i).trans (r.2.2.1.2.1 i).symm,?_⟩
  intro j
  fin_cases j
  · exact congrArg Prod.fst a
  · exact congrFun (congrArg Prod.snd a) 0
  · exact congrFun (congrArg Prod.snd a) 1
  · exact congrFun (congrArg Prod.snd a) 2
  · exact congrFun (congrArg Prod.snd a) 3
  · exact congrFun (congrArg Prod.snd a) 4
  · exact congrFun (congrArg Prod.snd a) 5
  · exact congrFun (congrArg Prod.snd a) 6
  · exact congrFun (congrArg Prod.snd a) 7
  · exact congrArg Prod.fst b
  · exact congrFun (congrArg Prod.snd b) 0
  · exact congrFun (congrArg Prod.snd b) 1
  · exact congrFun (congrArg Prod.snd b) 2
  · exact congrFun (congrArg Prod.snd b) 3
  · exact congrFun (congrArg Prod.snd b) 4
  · exact congrFun (congrArg Prod.snd b) 5
  · exact congrFun (congrArg Prod.snd b) 6
  · exact congrFun (congrArg Prod.snd b) 7

/-- For this pair of actual scheduled returns, the single question determines
    every future admission. Both comparisons start at the very same paid cut. -/
theorem complete (p : Active C hr x w s) (h0 : held (bank s.2 0))
    {z : St} (h : Follow true (bank s.2 1) z) :
    sameFutures C x (branch w false) (branch w true) ↔
    (answer C x (branch w false) ↔ answer C x (branch w true)) := by
  constructor
  · exact fun k => k screen
  · intro k
    obtain ⟨_,_,p0,r0,e0,y0,_⟩ := available p h0 h false
    obtain ⟨_,_,p1,r1,e1,y1,_⟩ := available p h0 h true
    apply transfer p0 p1
    apply bank_agreement p0 p1 ((grid s _).trans (grid s _).symm) (r0.trans r1.symm)
    apply determine (a := bank (actW s (offered false)).2 1)
      (b := bank (actW s (offered true)).2 1) (p0.2.2.1.2.2 1) (p1.2.2.1.2.2 1)
    · rw [e0,e1]
      rfl
    · rw [e0,e1]
      have q := y0.symm.trans (k.trans y1)
      have f : ∀ a b : Bool, (a = true ↔ b = true) → a = b := by decide
      exact f _ _ q

theorem all_future_test (p : Active C hr x w s) (h0 : held (bank s.2 0))
    {z : St} (h : Follow true (bank s.2 1) z) :
    let y := CompletionStudy.flip (bank s.2 1)
    Settles y ↔ ¬held y ∧ sameFutures C x (branch w false) (branch w true) := by
  exact (paid_test p h0 h).trans (and_congr_right fun _ => (complete p h0 h).symm)

end Blank362
