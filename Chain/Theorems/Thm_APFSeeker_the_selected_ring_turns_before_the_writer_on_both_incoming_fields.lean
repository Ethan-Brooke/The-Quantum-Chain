/-
APF Foundation Ledger — private research, Seeker 243
name: APFSeeker_the_selected_ring_turns_before_the_writer_on_both_incoming_fields
title: The chosen ring is held and turns once with equal spectator marks on both inputs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Knock132 and Seeker 242.
statement: The chosen ring is held and turns once with equal spectator marks on both inputs. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheCommonRawTurnAndTheEarlierFieldControl

set_option autoImplicit false

namespace Seeker.Raw243

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ gainPair tickFirst tickSecond)
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut zeroGain)
open Seeker.RingTest (D J rev readD)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open APFPaper5.K1.SideAndRing (held)
open APFMark.Inside (signZ twoModulators)
open Seeker.Fork240 Seeker.Source241 Seeker.Source242

theorem bothAt (s : Room) (l : held (Return.L s)) (r : held (Return.R s)) :
    ∀ j, held (context89 s.2 j) := by
  intro j
  fin_cases j
  · exact l
  · exact r

theorem bridge (k : Fin 2) (s t : Room)
    (e : Executes step (Return.pass Return.order) s t) (g : t.1 = s.1)
    (hs : ∀ j, held (context89 t.2 j)) :
    Executes step (sample k) s (Knock132.after k t) ∧ charge (sample k) ⊆ keys ∧
    (Knock132.after k t).1 = s.1 ∧
    (∀ j, held (context89 t.2 j)) ∧
    (∀ j, held (context89 (Knock132.after k t).2 j)) ∧
    readD (context89 (Knock132.after k t).2 k) = J (readD (context89 t.2 k)) := by
  have cost := (Return.pairRun Return.order s).2.1
  have exe : Executes step (sample k) s (Knock132.after k t) :=
    (executes_append step (Return.pass Return.order) (Knock132.nativeWord k) s _).mpr
      ⟨t,e,Knock132.nativeRuns k t⟩
  refine ⟨exe,?_,g,hs,Knock132.heldAfter k t.2 hs,actualTurn k t.2 (hs k)⟩
  rw [sample,charge_append,cost,Finset.empty_union]
  exact Knock132.nativeCost k

theorem before (k : Fin 2) (s : Room) :
    Executes step (sample k) s (sampled k s) ∧ charge (sample k) ⊆ keys ∧
    (sampled k s).1 = s.1 ∧
    (∀ j, held (context89 (Return.settled s).2 j)) ∧
    (∀ j, held (context89 (sampled k s).2 j)) ∧
    readD (context89 (sampled k s).2 k) = J (readD (context89 (Return.settled s).2 k)) :=
  bridge k s (Return.settled s) (Return.pairRun Return.order s).1
    (Return.pairRun Return.order s).2.2.1
    (bothAt (Return.settled s) (Return.bothSettled s).1 (Return.bothSettled s).2.1)

theorem equalMarks (k : Fin 2) (s t : Room) (e : s.2 = t.2) :
    (Return.settled s).2 = (Return.settled t).2 ∧
    (sampled k s).2 = (sampled k t).2 :=
  ⟨(First224.separate (Return.pass Return.order) (Return.pairRun Return.order s).1
    (Return.pairRun Return.order t).1).1 e,
    (First224.separate (sample k) (before k s).1 (before k t).1).1 e⟩

end Seeker.Raw243
