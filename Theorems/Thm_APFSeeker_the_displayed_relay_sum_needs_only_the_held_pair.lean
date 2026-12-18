/-
APF Foundation Ledger — private research, Seeker 260
name: APFSeeker_the_displayed_relay_sum_needs_only_the_held_pair
title: The actual two bank entries and their sum at any held cut
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Paper 5 Supplement v7.33, APFOne, Source241, Arrival255, Start256, Gate258, Write259 and Drive197.
statement: The actual two bank entries and their sum at any held cut. Original supplied world. Comparison through the original writer, no controller or schedule axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_FeedbackBeforeReset260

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

open APFSib.Undoing (splitA splitB famSum_pair relay_splits)
open Seeker.Relay196 (cutRead oppositeGates copySigns)
open Seeker.Frame194 (keepOther)

theorem phases (s : Room) (h : stable s) :
    ∃ p r : Fin 4, paired s (p,r) := by
  obtain ⟨p,l⟩ := Prepare150.phaseExists 0 s (h 0)
  obtain ⟨r,d⟩ := Prepare150.phaseExists 1 s (h 1)
  exact ⟨p,r,l,d⟩

theorem nextPair (s : Room) (p r : Fin 4) (e : paired s (p,r)) :
    paired (after 1 s) (p,r+1) :=
  ⟨(keepOther s 0 1 (by decide)).trans e.1,Prepare150.advance 1 s r e.2⟩

theorem bankAt (s : Room) (h : stable s) :
    members (bank s) = [splitA (reading s),splitB (reading s)] ∧
    famSum (members (bank s)) = relay (reading s) := by
  obtain ⟨p,r,e⟩ := phases s h
  have ctx := nextPair s p r e
  obtain ⟨a,b,c,d⟩ := oppositeGates r
  have eq : reading (bank s) = splitA (reading s) ∧
      Relay196.backSigns (bank s) = splitB (reading s) := by
    rw [Frame194.readAt s (p,r) e,Relay196.bank,(copySigns _).1,(copySigns _).2]
    exact ⟨Num4.ext (cutRead ctx 0 3) (cutRead ctx 0 7) (cutRead ctx 0 3) (cutRead ctx 0 7),
      Num4.ext ((cutRead ctx 1 3).trans a) ((cutRead ctx 1 7).trans b)
        ((cutRead ctx 1 2).trans c) ((cutRead ctx 1 6).trans d)⟩
  have m : members (bank s) = [splitA (reading s),splitB (reading s)] := by
    rw [Relay196.members,eq.1,eq.2]
  exact ⟨m,by rw [m,famSum_pair,relay_splits]⟩

end Seeker.Feed260
