/-
APF Foundation Ledger — private research, Seeker 245
name: APFSeeker_one_native_schedule_samples_the_sixteen_cuts_and_returns_the_field_and_both_readings
title: The same sixteen windows occur without a branch, preserving exactly the grid and both final readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Source242, Raw243 and Loader244.
statement: The same sixteen windows occur without a branch, preserving exactly the grid and both final readings. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_knock_comparisons_are_actual_prefixes_of_one_word
import Theorems.Thm_APFSeeker_the_coupled_step_turns_the_field_with_both_held_rings_on_the_two_original_keys
import Theorems.Thm_APFSeeker_the_physical_quarter_turn_passes_through_the_entire_incoming_packet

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

theorem beatRun : visits beat spin (fun s d => d = s) := by
  have two : charge twiceHere ⊆ keys := by
    rw [twiceHere,charge_append]
    exact Finset.union_subset (Knock132.nativeCost 0) (Knock132.nativeCost 0)
  refine ⟨by rw [beat,charge_append,charge_append]; exact Finset.union_subset two (Finset.union_subset two spinCost),?_⟩
  intro s hs
  obtain ⟨u,a,i,j,e,q⟩ := twoRun s hs
  obtain ⟨z,b,k,g,l,_⟩ := twoRun u i
  obtain ⟨t,c,f,n,r⟩ := spinRun z k
  have last : Executes step (twiceHere.append coupled) u t :=
    (executes_append step _ _ _ _).mpr ⟨z,b,c⟩
  have back : view z = view s := by rw [l,e]; simp [rev]
  refine ⟨t,(executes_append step _ _ _ _).mpr ⟨u,a,last⟩,f,by rw [n,back],
    r.trans (congrArg Prod.fst (g.trans j)),?_⟩
  rintro _ rfl
  exact ⟨.nil _,twiceHere.append coupled,s,u,rfl,rfl,hs,rfl,a,j,i,q,last⟩

theorem rowRun : visits rowWord slide (cycleOf spin) := by
  have h := link (fourVisits beatRun spinCycle) oneRun
  refine ⟨h.1,?_⟩
  intro s hs
  obtain ⟨t,e,a,b,c,d⟩ := h.2 s hs
  exact ⟨t,e,a,b,c,fun v k => d v (.inl ⟨v,k,rfl⟩)⟩

theorem sweepRun : visits sweep id menu := fourVisits rowRun slideCycle

theorem walkRun (s : Room) :
    charge walk ⊆ keys ∧ ∃ t, Executes step walk s t ∧ t.1 = s.1 ∧ stable t ∧
    view t = view (Return.settled s) ∧ ∀ v, menu (view (Return.settled s)) v → seen walk s t v := by
  obtain ⟨a,c,b,_⟩ := Return.pairRun Return.order s
  refine ⟨by rw [walk,charge_append,c,Finset.empty_union]; exact sweepRun.1,?_⟩
  obtain ⟨t,e,i,j,k,l⟩ := sweepRun.2 _ (before 0 s).2.2.2.1
  have eq : t.1 = (Return.settled s).1 :=
    Prod.ext k (congrArg (fun v : View => v.2.2) j)
  exact ⟨t,(executes_append step _ _ _ _).mpr ⟨_,a,e⟩,eq.trans b,i,j,fun v h => afterPrefix a (l v h)⟩

end Seeker.Past245
