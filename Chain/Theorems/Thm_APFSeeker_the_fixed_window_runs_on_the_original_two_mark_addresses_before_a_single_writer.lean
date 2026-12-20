/-
APF Foundation Ledger — private research, Seeker 245
name: APFSeeker_the_fixed_window_runs_on_the_original_two_mark_addresses_before_a_single_writer
title: The shared window uses the original mark addresses and keeps the full book and field
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Source242, Raw243 and Loader244.
statement: The shared window uses the original mark addresses and keeps the full book and field. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_first_ring_can_feed_both_places_before_the_two_native_knocks_with_no_extra_key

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


theorem prefixCost : charge common ⊆ keys := by
  have c := (Return.pairRun Return.order (earlier true true)).2.1
  have fee : charge sharedWord ⊆ keys := by
    change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators sharedWire)) ∪ ∅ ⊆ keys
    rw [Finset.union_empty]
    exact Dispatch.wireCost sharedWire
  rw [common,buildUp,twiceHere,charge_append,charge_append,charge_append,c,Finset.empty_union]
  exact Finset.union_subset fee (Finset.union_subset (Knock132.nativeCost 0) (Knock132.nativeCost 0))

theorem placeRun (s t : Room) (pre : Executes step (Return.pass Return.order) s t)
    (keep : t.1 = s.1) (ok : held (context89 t.2 0)) :
    ∃ u : Room, Executes step buildUp s u ∧ stable u ∧ u.1 = s.1 ∧
      (∀ j, context89 u.2 j = context89 t.2 0) := by
  have run : Executes step sharedWord t (sharedAt t) := ⟨sharedAt t,⟨trivial,rfl⟩,rfl⟩
  refine ⟨sharedAt t,(executes_append step _ _ _ _).mpr ⟨t,pre,run⟩,?_,keep,duplicate t⟩
  intro j
  rw [duplicate]
  exact ok

theorem sharing (s : Room) :
    charge common ⊆ keys ∧
    ∃ u z : Room, Executes step buildUp s u ∧ stable u ∧ u.1 = s.1 ∧
      (∀ j, context89 u.2 j = context89 (Return.settled s).2 0) ∧
      Executes step twiceHere u z ∧ stable z ∧ z.1 = s.1 ∧
      pairOf (native u.2) (native z.2) = pairRead (view u).1 (view u).1 := by
  obtain ⟨e,_,g,_⟩ := Return.pairRun Return.order s
  obtain ⟨u,a,b,c,d⟩ := placeRun s (Return.settled s) e g ((before 0 s).2.2.2.1 0)
  obtain ⟨z,go,hz,k,_,eq⟩ := twoRun u b
  have agree : (view u).2.1 = (view u).1 := congrArg readD ((d 1).trans (d 0).symm)
  rw [agree] at eq
  exact ⟨prefixCost,u,z,a,b,c,d,go,hz,k.trans c,eq⟩

end Seeker.Past245
