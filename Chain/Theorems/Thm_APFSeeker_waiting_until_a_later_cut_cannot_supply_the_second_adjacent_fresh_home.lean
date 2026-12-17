/-
APF Foundation Ledger — private research, Seeker 200
name: APFSeeker_waiting_until_a_later_cut_cannot_supply_the_second_adjacent_fresh_home
title: The obstruction to two adjacent fresh homes applies even when the tasks hold at different cuts
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 199 and 145, the original pair book, native clocks and word grammar, APFOne.OneParity.
statement: The obstruction to two adjacent fresh homes applies even when the tasks hold at different cuts. Original supplied receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_no_input_field_allows_a_word_to_serve_two_adjacent_fresh_home_tasks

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

theorem stays {a d : GCtx} (f : TiedGrid.Fr a d) (x : TiedGrid.St) (r : TiedGrid.Rc)
    (hit : x.1 r = true) : (TiedGrid.act f x).1 r = true := by
  have keep (k : TiedGrid.Rc) : Function.update x.1 k true r = true := by
    by_cases e : r = k
    · subst r
      exact Function.update_self ..
    · rw [Function.update_of_ne e,hit]
  cases f with
  | rd | rdPair | tick1 | tick2 => exact hit
  | mk w p u => exact keep (TiedGrid.wayRec w a p u)
  | mkPair p u => exact keep (TiedGrid.pairRec a p u)

theorem staysHere {g h : Ctx} (f : Fr g h) (x : St g) (r : TiedGrid.Rc)
    (hit : x.1.1 r = true) : (act f x).1.1 r = true := by
  cases f with
  | grid _ a => exact stays a _ r hit
  | marks | knockBoth => exact hit

theorem heldEntry {g h : Ctx} (w : Word Fr g h) {x : St g} {y : St h}
    (go : Executes step w x y) (r : TiedGrid.Rc)
    (hit : x.1.1 r = true) : y.1.1 r = true := by
  induction w with
  | nil => cases go; exact hit
  | cons f tail ih =>
    obtain ⟨_,⟨_,rfl⟩,rest⟩ := go
    exact ih rest (staysHere f _ r hit)

theorem successive {g : Ctx} {x : St g} {y z : Room} {u : Word Fr g gTwo}
    {v : Word Fr gTwo gTwo} (first : Executes step u x y) (later : Executes step v y z)
    {C : NNReal} {hr : Respects C} {p q : V3} (k : Fin 3)
    (adj : q = behind k p ∨ q = ahead k p)
    (a : servedAt C hr p y) (b : servedAt C hr q z) :
    x.1.1 (pairKey p) = true ∨ x.1.1 (pairKey q) = true := by
  have both := (executes_append step u v x z).mpr ⟨y,first,later⟩
  cases e : x.1.1 (pairKey p) with
  | true => exact Or.inl rfl
  | false =>
    have retained := heldEntry v later (pairKey p) (needsBook a)
    exact Or.inr (freshCenter both p e retained k q adj (needsBook b))

end Seeker.Clock200
