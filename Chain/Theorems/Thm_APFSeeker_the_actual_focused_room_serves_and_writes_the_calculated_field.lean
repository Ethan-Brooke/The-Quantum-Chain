/-
APF Foundation Ledger — private research, Seeker 259
name: APFSeeker_the_actual_focused_room_serves_and_writes_the_calculated_field
title: The actual reached room serves and writes the calibrated full field through the original process
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Paper 5 Supplement v7.33, APFOne, Source241, Arrival255, Start256 and Gate258.
statement: The actual reached room serves and writes the calibrated full field through the original process. Original supplied world. Comparison through the original writer, no controller or schedule axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_reset_loses_the_second_heading_before_the_writer_runs
import Theorems.Thm_APFSeeker_the_two_calibrated_packets_have_opposite_written_multipliers

set_option autoImplicit false

namespace Seeker.Write259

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
open Seeker.Start256
open Seeker.Gate258 (lead arrive agrees)
open Seeker.Source241 (initial written)
open Seeker.Raw243 (reset resetRun)
open Seeker.Pair083 (named83)
open Seeker.Ancestry250 (gainFor)
open Seeker.Derivation (flatWrite)
open APFPaper6.TwoWays (Joint2)
open Seeker.RingTest (J)

theorem hereAtTime (m : Memory) (i : Bool) :
    agreesHere (atTime i (src m)) (cutAt m i) := by
  cases i
  · exact lateSlice m
  · exact earlySlice m

theorem reached (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i : Bool) :
    reaches C hr (focused m i) ∧
    record m i = CornerScalar.state (multiplier m i) (flatWrite named83) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,go,h,_⟩ := Arrival255.original C hc hr m i
  obtain ⟨x,p,q⟩ := focusFrom (comparison (hereAtTime m i)).2.1 go
  have eq : x = focused m i :=
    (Origin248.endOf _ p).symm.trans (Origin248.endOf _ (throughFocus m i))
  subst x
  obtain ⟨u,v,_⟩ := recovery C hc hr q h
  exact ⟨u,v.trans (fromPacket m i)⟩

theorem exactEntry (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i : Bool) :
    step gTwo gTwo (TurnWriter.writer site) (Match128.six (focused m i)) (record m i) ∧
    (∀ r, (record m i).1.1 r = true ↔ r = key) ∧
    Return.cls C (record m i) = (alignTwo C hr site).carrier := by
  have e := (reached C hc hr m i).1.2.2
  exact ⟨e.1,Source241.exactBook C hc hr e.2,e.2⟩

end Seeker.Write259
