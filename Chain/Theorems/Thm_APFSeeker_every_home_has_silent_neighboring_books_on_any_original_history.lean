/-
APF Foundation Ledger — private research, Seeker 200
name: APFSeeker_every_home_has_silent_neighboring_books_on_any_original_history
title: No finite execution from the original point can put an original home record on any of its six immediate neighbors
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 199 and 145, the original pair book, native clocks and word grammar, APFOne.OneParity.
statement: No finite execution from the original point can put an original home record on any of its six immediate neighbors. Original supplied receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_every_executed_word_preserves_the_two_spatial_clocks_and_the_recorded_pair_addresses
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

open Seeker.Neighbors199 (light west)

theorem sameClock {o : V3} {c : GCtx} {x : TiedGrid.St} (ok : fits o c x)
    {d : GCtx} {p : V3} {s : Bool} (h : x.1 (TiedGrid.pairRec d p s) = true) :
    d.1 = d.2 := unique (ok.2 d p s h).1 (ok.2 d p s h).2

theorem blocked {o : V3} {c : GCtx} {x : TiedGrid.St} (ok : fits o c x)
    {p : V3} {s : Bool} (go : TwoWaysGrid.openPairAt p s x.2) : c.1 = c.2 :=
  unique (mustMeet ok.1 go).1 (mustMeet ok.1 go).2

theorem nextTo {o p : V3} {c : GCtx} {x : TiedGrid.St} (ok : fits o c x)
    (base : layer o 0 p) (j : Fin 3) :
    x.1 (pairKey (behind j p)) = false ∧ x.1 (pairKey (ahead j p)) = false := by
  have e := apart base j
  exact ⟨Bool.eq_false_iff.mpr (fun h => e.1 (ok.2 (0,0) _ false h).1),
    Bool.eq_false_iff.mpr (fun h => e.2 (ok.2 (0,0) _ false h).1)⟩

theorem unserved {b : Bool} {w : Word Fr gTwo gTwo} {y : Room}
    (go : Executes step w (launch b) y) (C : NNReal) (hr : Respects C) (j : Fin 3) :
    ¬ servedAt C hr (behind j site) y ∧ ¬ servedAt C hr (ahead j site) y := by
  have empty := nextTo (fromLaunch go) (center site) j
  exact ⟨(absent C hr _ y empty.1).1,(absent C hr _ y empty.2).1⟩

theorem xClock {b : Bool} {g : Ctx} {w : Word Fr gTwo g} {y : St g}
    (go : Executes step w (launch b) y) (p : V3) (hp : p = west ∨ p = light)
    (d : GCtx) (side : Bool) (entry : y.1.1 (TiedGrid.pairRec d p side) = true) :
    d = (2,2) := by
  have need : layer site 2 p := by
    rcases hp with rfl|rfl <;> unfold layer <;> decide
  obtain ⟨a,h⟩ := (fromLaunch go).2 _ _ _ entry
  exact Prod.ext (unique a need) (unique h need)

theorem atHome {b : Bool} {g : Ctx} {w : Word Fr gTwo g} {y : St g}
    (go : Executes step w (launch b) y) (p : V3)
    (hit : y.1.1 (pairKey p) = true) (q : V3) (nz : y.1.2 q p ≠ zeroJ) :
    g.1.2 = 0 ∧ g.1.2 + 1 = 1 := by
  have ok := fromLaunch go
  have zero := (ok.2 (0,0) p false hit).2
  have now := (ok.1 q p nz).2
  exact ⟨unique now zero,possibleAxis now zero⟩

end Seeker.Clock200
