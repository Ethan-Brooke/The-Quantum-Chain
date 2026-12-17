/-
APF Foundation Ledger — private research, Seeker 201
name: APFSeeker_the_two_local_settings_are_separate_offers_and_their_retained_addresses_reveal_both
title: The full receiver retains the chosen filter but marks alone do not select a grid from these offers
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 200 and 138, the original grid, opposed-pair writer and native clock.
statement: The full receiver retains the chosen filter but marks alone do not select a grid from these offers. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_filtered_routes_preserve_the_complete_held_tasks_at_all_three_homes
import Theorems.Thm_APFSeeker_each_chosen_filter_adds_one_fresh_address_to_the_shared_five
import Theorems.Thm_APFSeeker_the_word_grid_statements_for_held_ring_and_original_service

set_option autoImplicit false

namespace Seeker.Flanks201

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond)
open APFPaper6.MarkGrid (ahead behind)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (gainPair madePairF)
open Seeker.Clock200

theorem blank (a b : Bool) : s3.1.1 (addr a b) = false := by
  change Function.update (Function.update (Function.update s0.1.1 (pairKey hub) true)
    (pairKey north) true) (pairKey hub) true (addr a b) = false
  rw [Function.update_of_ne (Ne.symm (different a b hub)),
    Function.update_of_ne (Ne.symm (different a b north)),
    Function.update_of_ne (Ne.symm (different a b hub))]
  change decide (addr a b = pairKey site) = false
  exact decide_eq_false (Ne.symm (different a b site))

theorem address (a b c d : Bool) : addr a b = addr c d ↔ a = c ∧ b = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem retainAfter (x : Room) (a b c d : Bool) (F G K L : JField)
    (h : x.1.1 (addr c d) = false) :
    let u := carry (updated x (addr a b) F) G
    let v := carry (updated x (addr c d) K) L
    u.2 = v.2 ∧ (u.1.1 (addr c d) = true ↔ a = c ∧ b = d) := by
  refine ⟨rfl,?_⟩
  change Function.update x.1.1 (addr a b) true (addr c d) = true ↔ _
  rw [← address]
  by_cases e : addr a b = addr c d
  · rw [e,Function.update_self]
    simp
  · rw [Function.update_of_ne (Ne.symm e),h]
    simp [e]

theorem retained (a b c d : Bool) :
    (finished a b).2 = (finished c d).2 ∧
    ((finished a b).1.1 (addr c d) = true ↔ a = c ∧ b = d) :=
  retainAfter s3 a b c d (offered a b) (right (offered a b))
    (offered c d) (right (offered c d)) (blank c d)

theorem allChoices (x : Room) (h : x.1 = s3.1) (a b : Bool) :
    ∃ z : Room, Executes step (route a b) x z ∧ z.1 = (waiting a b).1 ∧ z.2 = x.2 := by
  have e : x.1.2 = prepared := (congrArg Prod.snd h).trans field3
  have r := runRoute a b x e
  exact ⟨_,r,Seeker.WordGrid138.sameGrid _ h r (actual a b),rfl⟩

theorem fixedWord {x y : Room} (eq : x.1 = y.1) (w : Word Fr gTwo gTwo)
    (a b c d : Bool) (u : Executes step w x (finished a b))
    (v : Executes step w y (finished c d)) : a = c ∧ b = d := by
  have e := Seeker.WordGrid138.sameGrid _ eq u v
  have k := (retained a b a b).2.mpr ⟨rfl,rfl⟩
  have q := congrFun (congrArg Prod.fst e) (addr a b)
  obtain ⟨l,r⟩ := (retained c d a b).2.mp (q.symm.trans k)
  exact ⟨l.symm,r.symm⟩

end Seeker.Flanks201
