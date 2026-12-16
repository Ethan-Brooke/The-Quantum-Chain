/-
APF Foundation Ledger — private research, Seeker 200
name: APFSeeker_the_way_and_pair_makings_preserve_the_clock_of_every_occupied_place_and_record
title: The single way and pair filters cannot move an entry and a successful pair write keeps the right address
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 199 and 145, the original pair book, native clocks and word grammar, APFOne.OneParity.
statement: The single way and pair filters cannot move an entry and a successful pair write keeps the right address. Original supplied receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheRelativeParityOfAPlaceAtEachClockAndWhatThePairBookCanHold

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

open APFPaper6.TwoWaysGrid (madeF madeFirstF madeSecondF madePairF openPairAt)
variable {o : V3} {c : GCtx} {F : JField} {B : TiedGrid.Rc → Bool}

theorem filterOne (h : support o c F) (w : Bool) (p : V3) (u : Bool) :
    support o c (madeF w p u F) := by
  intro q r nz
  apply h q r
  intro e
  apply nz
  cases w
  · simp only [madeF,madeSecondF]
    split
    · subst r
      rw [e]
      cases u <;> rfl
    · rfl
  · simp only [madeF,madeFirstF]
    split
    · subst q
      rw [e]
      cases u <;> rfl
    · rfl

theorem filterBoth (h : support o c F) (p : V3) (u : Bool) :
    support o c (madePairF p u F) := by
  intro q r nz
  apply h q r
  intro e
  apply nz
  simp only [madePairF,onlyAtJ]
  split
  · next hqr =>
      obtain ⟨rfl,rfl⟩ := hqr
      rw [e]
      cases u <;> rfl
  · rfl

theorem wayBook (h : ledger o B) (w : Bool) (p : V3) (u : Bool) :
    ledger o (Function.update B (TiedGrid.wayRec w c p u) true) := by
  intro d q t e
  rw [Function.update_of_ne (show TiedGrid.pairRec d q t ≠ TiedGrid.wayRec w c p u
    from fun h => nomatch h)] at e
  exact h _ _ _ e

theorem mustMeet {p : V3} {u : Bool} (h : support o c F) (go : openPairAt p u F) :
    layer o c.1 p ∧ layer o c.2 p := by
  apply h p p
  intro e
  apply go
  rw [e]
  cases u <;> rfl

theorem pairBook {p : V3} {u : Bool} (h : ledger o B) (s : support o c F)
    (go : openPairAt p u F) :
    ledger o (Function.update B (TiedGrid.pairRec c p u) true) := by
  intro d q t e
  by_cases k : TiedGrid.pairRec d q t = TiedGrid.pairRec c p u
  · simp only [TiedGrid.pairRec, Sum.inr.injEq, Prod.mk.injEq] at k
    obtain ⟨rfl,a,b,_⟩ := k
    rw [a,b]
    exact mustMeet s go
  · rw [Function.update_of_ne k] at e
    exact h _ _ _ e

end Seeker.Clock200
