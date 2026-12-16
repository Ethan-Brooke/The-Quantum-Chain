/-
APF Foundation Ledger — private research, Seeker 200
name: APFSeeker_no_input_field_allows_a_word_to_serve_two_adjacent_fresh_home_tasks
title: No word from any initial field can acquire fresh original home records on adjacent sites
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 199 and 145, the original pair book, native clocks and word grammar, APFOne.OneParity.
statement: No word from any initial field can acquire fresh original home records on adjacent sites. Original supplied receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_first_new_home_write_anchors_every_later_home_in_the_same_parity_class
import Theorems.Thm_APFSeeker_the_full_B06_task_at_a_place_requires_its_clock_zero_address_to_be_present

set_option autoImplicit false

namespace Seeker.Clock200

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond)
open APFPaper6.MarkGrid (ahead behind)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)

variable {g h : Ctx} {x : St g} {y : St h} {w : Word Fr g h}

theorem newHomes (go : Executes step w x y) :
    ∃ o : V3, ∀ p, x.1.1 (pairKey p) = false → y.1.1 (pairKey p) = true → layer o 0 p := by
  have init : progress x.1.1 g.1 x.1 := Or.inl (fun _ e => Or.inl e)
  rcases gains w go init with l|⟨o,_,r⟩
  · exact ⟨site,fun p e a => False.elim (Bool.false_ne_true (e.symm.trans ((l p a).resolve_right id)))⟩
  · exact ⟨o,fun p e a => (r p a).resolve_left (fun bad => Bool.false_ne_true (e.symm.trans bad))⟩

theorem freshCenter (go : Executes step w x y) (p : V3) (off : x.1.1 (pairKey p) = false)
    (onBit : y.1.1 (pairKey p) = true) (k : Fin 3) :
    ∀ q, q = behind k p ∨ q = ahead k p → y.1.1 (pairKey q) = true → x.1.1 (pairKey q) = true := by
  obtain ⟨o,d⟩ := newHomes go
  have nope := apart (d p off onBit) k
  intro q near hit
  cases prev : x.1.1 (pairKey q) with
  | true => rfl
  | false =>
    have bad := d q prev hit
    rcases near with rfl|rfl
    · exact False.elim (nope.1 bad)
    · exact False.elim (nope.2 bad)

theorem necessary {v : Word Fr g gTwo} {z : Room} (go : Executes step v x z)
    {C : NNReal} {hr : Respects C} {p q : V3} (k : Fin 3)
    (adj : q = behind k p ∨ q = ahead k p)
    (a : servedAt C hr p z) (b : servedAt C hr q z) :
    x.1.1 (pairKey p) = true ∨ x.1.1 (pairKey q) = true := by
  cases e : x.1.1 (pairKey p) with
  | true => exact Or.inl rfl
  | false => exact Or.inr (freshCenter go p e (needsBook a) k q adj (needsBook b))

open Seeker.Neighbors199 (west light)

theorem bothNeeded {v : Word Fr g gTwo} {z : Room} (go : Executes step v x z)
    {C : NNReal} {hr : Respects C} (off : x.1.1 (pairKey site) = false)
    (a : servedAt C hr site z) (l : servedAt C hr west z) (r : servedAt C hr light z) :
    x.1.1 (pairKey west) = true ∧ x.1.1 (pairKey light) = true := by
  have t := freshCenter go site off (needsBook a) 0
  exact ⟨t west (Or.inl rfl) (needsBook l),t light (Or.inr rfl) (needsBook r)⟩

end Seeker.Clock200
