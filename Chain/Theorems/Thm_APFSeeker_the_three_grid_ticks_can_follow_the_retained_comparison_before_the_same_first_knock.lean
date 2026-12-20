/-
APF Foundation Ledger — private research, Seeker 256
name: APFSeeker_the_three_grid_ticks_can_follow_the_retained_comparison_before_the_same_first_knock
title: Both measured clock cuts occur after precisely the same native capture and before the original lower knock
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Timing247, Contact249 and Arrival255.
statement: Both measured clock cuts occur after precisely the same native capture and before the original lower knock. Original supplied world. Comparison before service, no controller or schedule axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_a_positive_cell_read_only_restricts_admission_for_every_continuation_after_capture

import Theorems.Thm_APFSeeker_a_lap_of_the_first_way_commutes_with_the_common_capture_on_the_whole_room

set_option autoImplicit false

namespace Seeker.Start256

open APFPaper1.Continuation APFPaper6 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.RingTest (D rev)
open Seeker.Five097 (canonical97)
open Seeker.Fork240 (ready history)
open Seeker.Source241 (reaches)
open Seeker.Knock132 (nativeWord)
open Seeker.Past245
open Seeker.Read246
open Seeker.Timing247 (onset captured observe tag enter)
open Seeker.Contact249
open Seeker.Origin248 (entrance earlierSign)
open Seeker.Ancestry250 (cutAt high)
open Seeker.Arrival255

theorem serviceSplit : service = onset.append resume := by
  simp only [service,Contact249.route,lower,resume,remaining,Word.append_assoc]

theorem restAt (s : Room) :
    Executes step remaining (captured s) (endRow s) ∧ charge remaining ⊆ keys := by
  have decomp : Contact249.route = onset.append remaining := by
    simp only [Contact249.route,lower,remaining,Word.append_assoc]
  obtain ⟨e,k,_⟩ := Contact249.path s
  rw [decomp] at e k
  rw [charge_append] at k
  exact ⟨(splitAfter (enter s).1 _ _).mp e,Finset.Subset.trans Finset.subset_union_right k⟩

theorem exchange (x y : Room) (i : Bool) :
    Executes step (plain i) x y ↔ Executes step ((pause i).append service) x y := by
  rw [plain,serviceSplit,splitAfter (enter x).1,splitAfter (clocks x i).2.2,
    splitAfter (clocks x i).2.1,splitAfter (enter (atTime i x)).1]

theorem sameCharge (i : Bool) :
    charge (plain i) = charge ((pause i).append service) := by
  rw [plain,serviceSplit,charge_append,charge_append,charge_append,charge_append,
    (clocks (src Pair083.named83) i).1,Finset.empty_union,Finset.empty_union]

theorem bothCuts (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i : Bool) :
    let s := atTime i (src m)
    delivered C hr (src m) (pause i) s (cutAt m i) ∧
    Agree (0,0) site Origin248.bottom (startRow s) ∧ (high s ↔ savedBit m = i) := by
  obtain ⟨a,b⟩ := twoTimes C hc hr m
  obtain ⟨c,d,_⟩ := matchTimes C hc hr m
  obtain ⟨_,_,_,_,p,q⟩ := twoSigns m
  cases i
  · exact ⟨b,q,d⟩
  · exact ⟨a,p,c⟩

end Seeker.Start256
