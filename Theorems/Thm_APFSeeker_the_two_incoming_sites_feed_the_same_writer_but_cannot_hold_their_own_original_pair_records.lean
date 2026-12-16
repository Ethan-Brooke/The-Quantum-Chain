/-
APF Foundation Ledger — private research, Seeker 200
name: APFSeeker_the_two_incoming_sites_feed_the_same_writer_but_cannot_hold_their_own_original_pair_records
title: Both neighboring contributions feed the unchanged original writer yet neither flank can satisfy its own original task
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 199 and 145, the original pair book, native clocks and word grammar, APFOne.OneParity.
statement: Both neighboring contributions feed the unchanged original writer yet neither flank can satisfy its own original task. Original supplied receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_every_home_has_silent_neighboring_books_on_any_original_history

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

open Seeker.Neighbors199

theorem flankBlock {b : Bool} {g : Ctx} {w : Word Fr gTwo g} {y : St g}
    (go : Executes step w (launch b) y) (p : V3) (hp : p = west ∨ p = light) :
    y.1.1 (pairKey p) = false := by
  have z := nextTo (fromLaunch go) (center site) 0
  rcases hp with rfl|rfl
  · exact z.1
  · exact z.2

theorem neverServed {b : Bool} {w : Word Fr gTwo gTwo} {y : Room}
    (go : Executes step w (launch b) y) (C : NNReal) (hr : Respects C)
    (p : V3) (hp : p = west ∨ p = light) :
    ¬ servedAt C hr p y ∧ Seeker.Return.cls C y ≠ (alignTwo C hr p).carrier ∧
    ¬ runs (.grid APFMark.Inside.twoModulators (.rdPair (0,0) p false)) y ∧
    ¬ runs (writer p) y := by
  obtain ⟨u,v,z⟩ := absent C hr p y (flankBlock go p hp)
  refine ⟨u,v,z,?_⟩
  intro r
  have atZero := (mustMeet (p := p) (u := false) (fromLaunch go).1 r).1
  have atTwo : layer site 2 p := by rcases hp with rfl|rfl <;> unfold layer <;> decide
  exact (by decide : (0 : Fin 3) ≠ 2) (unique atZero atTwo)

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    HeldGrid138.OriginalRun C hr b 0 ∧
    Executes step throughFive (launch b) (five b) ∧
    (∀ p, p = west ∨ p = light → gather (four b).1.2 2 p ((five b).1.2 site p)) ∧
    (∀ q s, ¬ TwoWaysGrid.openPairAt q s (five b).1.2) ∧
    step late gTwo (TickOrbit101.tick .third) (five b) (six b) ∧
    step gTwo gTwo (writer site) (six b) (flatWrite named83) ∧
    (flatWrite named83).1.2 site site = TwoWays.jadd (share b APFSib.Undoing.splitA)
      (share b APFSib.Undoing.splitB) ∧
    (flatWrite named83).1.2 site site = (⟨0,0,0,-4⟩,⟨0,4,0,0⟩) ∧
    Complete C hr b Coupling.trial (flatFinish named83) ∧
    ∀ w : Word Fr gTwo gTwo, ∀ y : Room, Executes step w (launch b) y →
      ¬ servedAt C hr west y ∧ ¬ servedAt C hr light y := by
  obtain ⟨r,e,both,t,f,a,j,_,bill⟩ := positive C hc hr b
  refine ⟨r,e,both,?_,t,f,a,j,bill,fun _ _ go => unserved go C hr 0⟩
  intro q s head
  exact (by decide : (0 : Fin 3) ≠ 2) (blocked (fromLaunch e) head)

end Seeker.Clock200
