/-
APF Foundation Ledger — private research, Seeker 260
name: APFSeeker_FeedbackBeforeReset260
title: The same physical relay at two prewrite cuts
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Paper 5 Supplement v7.33, APFOne, Source241, Arrival255, Start256, Gate258, Write259 and Drive197.
statement: The same physical relay at two prewrite cuts. Original supplied world. Comparison through the original writer, no controller or schedule axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_answers_merge_before_the_same_writer_and_all_its_future_uses
import Theorems.Thm_APFSeeker_one_timing_reverses_the_entire_written_field_but_keeps_both_raw_memories
import Theorems.Thm_APFSeeker_every_common_continuation_after_the_paid_write_has_the_same_admission
import Theorems.Thm_APFSeeker_the_native_reread_after_the_keeper_recovers_only_the_same_positive_entry
import Theorems.Thm_APFSeeker_all_three_address_histories_reaching_the_original_carrier_agree_on_every_paid_future
import Theorems.Thm_APFSeeker_a_fixed_grid_word_cannot_copy_the_two_open_headings
import Theorems.Thm_APFSeeker_the_same_eight_ticks_without_the_feedback_serve_but_have_a_different_paid_reading
import Theorems.Thm_APFSeeker_the_original_trial_passes_the_relay_to_both_rings_at_the_same_three_keys

set_option autoImplicit false

namespace Seeker.Feed260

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
open Seeker.Write259 (cleared focused)
open Seeker.Relay196 (bank present)
open Seeker.Drive197 (endRoom)
open Seeker.Knock132 (after)
open Seeker.Timing247 (aim)
open Seeker.Raw243 (native headings)
open Seeker.Domain089 (context89)
open Seeker.Frame194 (paired reading)
open Seeker.RingTest (readD)
open Seeker.Relay196 (members reopened)
open Seeker.Drive197 (lit loaded toggle)
open APFPaper6.TurnRule3 (Num4)
open APFPaper6.MarkWorld (relay)
open APFSib.Undoing (famSum)
open APFMark.Inside (signZ drawCell)
open LawsOfForm (value)

/-- The earlier tap is after one knock of the selected ring. The later tap is at the last row. -/
def probe (late : Bool) (s : Room) : Room :=
  if late then endRow s else after 0 (selectedRow s)

def reachProbe (late : Bool) : W :=
  if late then remaining else (((nativeWord 0).append choose).append (nativeWord 0))

/-- The offer is independent of the mark. The clock and tap position are prescribed. -/
def approach (late i : Bool) : W :=
  (onset.append (pause i)).append (reachProbe late)

def feedback (late i : Bool) : W := (approach late i).append Drive197.lap

noncomputable def before (late i : Bool) : W :=
  ((feedback late i).append reset).append (FieldLap130.lap false)

noncomputable def whole (late i : Bool) : W :=
  (before late i).append Coupling.trial

def mask (s : Room) : Bool × Bool :=
  let q := famSum (members (bank s))
  (lit true q,lit false q)

def drives (s : Room) : Bool × Bool :=
  ((context89 s.2 0).1,(context89 s.2 1).1)

def outputs (s : Room) : D × D := ((view s).1,(view s).2.1)

end Seeker.Feed260
