/-
APF Foundation Ledger — private research, Seeker 256
name: APFSeeker_the_original_writer_and_full_history_survive_at_both_times_from_one_captured_room
title: The original writer and the whole three-key history run at either time after the common comparison
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Timing247, Contact249 and Arrival255.
statement: The original writer and the whole three-key history run at either time after the common comparison. Original supplied world. Comparison before service, no controller or schedule axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_three_grid_ticks_can_follow_the_retained_comparison_before_the_same_first_knock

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

theorem reprice (C : NNReal) (hr : Respects C) (x y : Room) (u v : W)
    (a : history C hr x u y keys 3) (b : Executes step v x y) (k : charge v = charge u) :
    history C hr x v y keys 3 := by
  have d := k.trans a.2.2.1
  exact ⟨b,a.2.1,d,Relative225.price C x y v b keys d 3 Fork240.basic⟩

theorem plainReceipt (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i : Bool) :
    receipt C hr m i (plain i) := by
  obtain ⟨p,l,h⟩ := bothCuts C hc hr m i
  refine ⟨p,(enter _).1,(clocks _ i).2.2,(restAt _).1,l,h,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,a,_,r,_,_,g,_,e,j,y⟩ := p
  have u := reprice C hr _ _ _ _ y ((exchange _ _ i).mpr y.1) (sameCharge i)
  rw [← e] at u
  exact ⟨a,r,g,u.2.2.2.2.1.mpr (y.2.2.2.2.1.mp j),u⟩

theorem admitIff (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (b i : Bool) :
    admitted C (src m) (trial b i) ↔ savedBit m = b := by
  obtain ⟨_,_,_,_,_,_,_,_,_,j,_⟩ := plainReceipt C hc hr m i
  exact (readAdmission C (src m) b ((pause i).append resume)).trans
    (by rw [savedAtSource]; exact and_iff_left j)

theorem runIf (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (b i : Bool) :
    receipt C hr m i (trial b i) ↔ savedBit m = b := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,j,_⟩
    exact (admitIff C hc hr m b i).mp j
  · intro e
    obtain ⟨p,f,g,k,l,h,a,r,s,_,y⟩ := plainReceipt C hc hr m i
    have u := (readThen (src m) b ((pause i).append resume) (ready a)).mpr
      ⟨(savedAtSource m).trans e,y.1⟩
    exact ⟨p,f,g,k,l,h,a,r,s,(admitIff C hc hr m b i).mpr e,
      reprice C hr _ _ _ _ y u (samePrice b _)⟩

end Seeker.Start256
