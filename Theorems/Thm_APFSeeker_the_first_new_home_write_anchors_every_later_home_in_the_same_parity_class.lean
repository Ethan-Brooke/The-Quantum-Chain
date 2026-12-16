/-
APF Foundation Ledger — private research, Seeker 200
name: APFSeeker_the_first_new_home_write_anchors_every_later_home_in_the_same_parity_class
title: The first new clock zero home anchors the later addresses even for an arbitrary initial field
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 199 and 145, the original pair book, native clocks and word grammar, APFOne.OneParity.
statement: The first new clock zero home anchors the later addresses even for an arbitrary initial field. Original supplied receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheOriginalHomeEntriesGainedFromAnArbitraryGridBook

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

variable {old : TiedGrid.Rc → Bool} {c d : GCtx} {x y : TiedGrid.St}

theorem quiet (h : progress old c x)
    (same : ∀ p, y.1 (pairKey p) = x.1 (pairKey p))
    (moves : ∀ o, support o c x.2 → support o d y.2) : progress old d y := by
  rcases h with l|⟨o,s,r⟩
  · exact Or.inl (fun p e => l _ ((same p).symm.trans e))
  · exact Or.inr ⟨o,moves o s,fun p e => r _ ((same p).symm.trans e)⟩

theorem writing (h : progress old c x) (p : V3) (side : Bool)
    (go : TwoWaysGrid.openPairAt p side x.2) :
    progress old c (TiedGrid.madePair c p side x) := by
  have gained (q : V3) (hit : (TiedGrid.madePair c p side x).1 (pairKey q) = true) :
      x.1 (pairKey q) = true ∨ q = p ∧ c.1 = 0 := by
    by_cases eq : pairKey q = TiedGrid.pairRec c p side
    · simp only [pairKey,TiedGrid.pairRec,Sum.inr.injEq,Prod.mk.injEq] at eq
      exact Or.inr ⟨eq.1,eq.2.1.symm⟩
    · change Function.update x.1 (TiedGrid.pairRec c p side) true (pairKey q) = true at hit
      rw [Function.update_of_ne eq] at hit
      exact Or.inl hit
  rcases h with l|⟨o,s,r⟩
  · by_cases e : c = (0,0)
    · subst c
      refine Or.inr ⟨p,point p (TwoWaysGrid.gainPair side (x.2 p p)),?_⟩
      intro q hit
      rcases gained q hit with prev|⟨rfl,_⟩
      · exact Or.inl ((l q prev).resolve_right id)
      · exact Or.inr (center _)
    · apply Or.inl
      intro q hit
      have diff : pairKey q ≠ TiedGrid.pairRec c p side := by
        intro eq
        simp only [pairKey,TiedGrid.pairRec,Sum.inr.injEq,Prod.mk.injEq] at eq
        exact e (Prod.ext eq.2.1.symm eq.2.2.1.symm)
      change Function.update x.1 (TiedGrid.pairRec c p side) true (pairKey q) = true at hit
      rw [Function.update_of_ne diff] at hit
      exact l q hit
  · refine Or.inr ⟨o,filterBoth s p side,?_⟩
    intro q hit
    rcases gained q hit with prev|⟨rfl,clock⟩
    · exact r q prev
    · exact Or.inr (clock ▸ (mustMeet s go).1)

theorem gridProgress (f : TiedGrid.Fr c d) (h : progress old c x)
    (go : TiedGrid.runs f x) : progress old d (TiedGrid.act f x) := by
  cases f with
  | rd => exact h
  | rdPair => exact h
  | mk w p u =>
    apply quiet h _ (fun _ s => filterOne s w p u)
    intro q
    change Function.update x.1 (TiedGrid.wayRec w c p u) true (pairKey q) = x.1 (pairKey q)
    rw [Function.update_of_ne (show pairKey q ≠ TiedGrid.wayRec w c p u from fun a => nomatch a)]
  | mkPair p u => exact writing h p u go
  | tick1 => exact quiet h (fun _ => rfl) (fun _ => leftStep)
  | tick2 => exact quiet h (fun _ => rfl) (fun _ => rightStep)

theorem oneStep {g h : Ctx} (f : Fr g h) {z : St g}
    (ok : progress old g.1 z.1) (go : runs f z) : progress old h.1 (act f z).1 := by
  cases f with
  | grid _ a => exact gridProgress a ok go
  | marks => exact ok
  | knockBoth => exact quiet ok (fun _ => rfl) (fun _ => phaseStep)

theorem gains {g h : Ctx} {z : St g} {t : St h} (w : Word Fr g h)
    (go : Executes step w z t) (ok : progress old g.1 z.1) : progress old h.1 t.1 := by
  induction w with
  | nil => cases go; exact ok
  | cons f tail ih =>
    obtain ⟨u,⟨run,rfl⟩,rest⟩ := go
    exact ih rest (oneStep f ok run)

end Seeker.Clock200
