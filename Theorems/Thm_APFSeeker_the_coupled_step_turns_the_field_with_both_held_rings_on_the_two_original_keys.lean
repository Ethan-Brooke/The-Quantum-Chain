/-
APF Foundation Ledger — private research, Seeker 245
name: APFSeeker_the_coupled_step_turns_the_field_with_both_held_rings_on_the_two_original_keys
title: The existing simultaneous step and single ring steps transport the literal readings and keep the grid book
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Source242, Raw243 and Loader244.
statement: The existing simultaneous step and single ring steps transport the literal readings and keep the grid book. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheCommonSweepOfTheTwoKnockWindowsOnTheOriginalTrial

set_option autoImplicit false

namespace Seeker.Past245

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
open Seeker.Fork240 Seeker.Source241 Seeker.Source242 Seeker.Raw243
open APFPaper6.MarkWorld (SideOpen relay)
open APFPaper6.MarkGrid (ahead behind tickField)
open APFPaper6.TwoWaysGrid (swapJ openSecondAt madeF madePairF)
open APFOne.CornerScalar (field joint num)
open Seeker.Coupling (height)
open Seeker.Loader244 (inlet demand light full)
open Seeker.Knock132 (afterMem nativeWord after)

theorem spinCost : charge coupled ⊆ keys := by
  change keptFrag gTwo gTwo gTwo (.knockBoth (0,0)) ∪ ∅ ⊆ keys
  rw [Finset.union_empty,keys,ServingMotion.original_records]
  intro r h
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
  exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)

theorem spinRun (s : Room) (hs : stable s) :
    ∃ t, Executes step coupled s t ∧ stable t ∧ view t = spin (view s) ∧ t.1.1 = s.1.1 := by
  let m := afterMem 1 s.2
  have g := Knock132.heldAfter 1 s.2 hs
  refine ⟨act (.knockBoth (0,0)) s,⟨_,⟨trivial,rfl⟩,rfl⟩,
    Knock132.heldAfter 0 m g,?_,rfl⟩
  change (readD (context89 (afterMem 0 m) 0),readD (context89 (afterMem 0 m) 1),turnField s.1.2) = _
  rw [actualTurn 0 m (g 0),unselected 0 1 m (by decide)]
  unfold m
  rw [unselected 1 0 s.2 (by decide),actualTurn 1 s.2 (hs 1)]
  rfl

theorem oneRun : visits (nativeWord 0) slide (fun _ _ => False) := by
  refine ⟨Knock132.nativeCost 0,?_⟩
  intro s hs
  refine ⟨after 0 s,Knock132.nativeRuns 0 s,Knock132.heldAfter 0 _ hs,?_,rfl,fun _ u => u.elim⟩
  simp only [view,Knock132.after,slide,actualTurn 0 _ (hs 0),unselected 0 1 _ (by decide)]

theorem twoRun (s : Room) (hs : stable s) :
    ∃ t, Executes step twiceHere s t ∧ stable t ∧ t.1 = s.1 ∧
      view t = (rev (view s).1,(view s).2) ∧
      pairOf (native s.2) (native t.2) = pairRead (view s).1 (view s).2.1 := by
  let u := after 0 s
  refine ⟨after 0 u,(executes_append step _ _ _ _).mpr
    ⟨u,Knock132.nativeRuns 0 s,Knock132.nativeRuns 0 u⟩,
    Knock132.heldAfter 0 _ (Knock132.heldAfter 0 _ hs),rfl,?_,?_⟩
  · simp only [view,u,Knock132.after,twiceSelected 0 s.2 hs,unselected 0 1 _ (by decide)]
  · exact Loader244.demandFormula s.2 hs

end Seeker.Past245
