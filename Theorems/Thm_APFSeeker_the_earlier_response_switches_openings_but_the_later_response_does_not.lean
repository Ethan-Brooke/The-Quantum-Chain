/-
APF Foundation Ledger — private research, Seeker 260
name: APFSeeker_the_earlier_response_switches_openings_but_the_later_response_does_not
title: The two display weights and the actual opening choices at both cuts
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Paper 5 Supplement v7.33, APFOne, Source241, Arrival255, Start256, Gate258, Write259 and Drive197.
statement: The two display weights and the actual opening choices at both cuts. Original supplied world. Comparison through the original writer, no controller or schedule axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_both_taps_are_reached_by_fixed_words_before_reset
import Theorems.Thm_APFSeeker_the_displayed_relay_sum_needs_only_the_held_pair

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

theorem early (s : Room) :
    let t := probe false s
    mask t = (tag s,!tag s) ∧
    Drive197.measured t = (if tag s then (8,0) else (0,8)) := by
  intro t
  have out := (halfRow s).2.2
  have e : reading t = headings (J (aim (headRead s) (tag s))) (headRead s) :=
    congrArg (fun z : D × D => headings z.1 z.2) out
  rw [mask,Drive197.measured,(bankAt t (halfRow s).2.1).2,e]
  exact (show ∀ d : D, ∀ b : Bool,
    let v := relay (headings (J (aim d b)) d)
    (lit true v,lit false v) = (b,!b) ∧
    Drive197.weights v = (if b then (8,0) else (0,8)) by decide +kernel) _ _

theorem lastRow (s : Room) :
    let t := probe true s
    mask t = (false,true) ∧ Drive197.measured t = (0,8) := by
  intro t
  obtain ⟨_,h,e⟩ := west s
  have f : reading t = headings (aim (headRead s) (tag s)) (J (aim (headRead s) (tag s))) := e
  rw [mask,Drive197.measured,(bankAt t h).2,f]
  exact (show ∀ d : D, let v := relay (headings d (J d))
    (lit true v,lit false v) = (false,true) ∧ Drive197.weights v = (0,8)
    by decide +kernel) _

theorem fromSource (m : Memory) (i : Bool) :
    headRead (atTime i (src m)) = headRead (entrance m true) ∧
    tag (atTime i (src m)) = savedBit m := by
  apply Contact249.readSame
  cases i <;> rfl

theorem fromMarks (d e : D) (i : Bool) :
    let s := atTime i (src (canonical97 d e))
    headRead s = J d ∧ tag s = (d.1 == e.1) ∧
    mask (probe false s) = ((d.1 == e.1),!(d.1 == e.1)) ∧
    mask (probe true s) = (false,true) := by
  intro s
  obtain ⟨a,b⟩ := fromSource (canonical97 d e) i
  have c : tag s = (d.1 == e.1) := b.trans (onMarks d e)
  exact ⟨a.trans (Contact249.shown _ d e),c,
    (early s).1.trans (congrArg (fun u => (u,!u)) c),(lastRow s).1⟩

end Seeker.Feed260
