/-
APF Foundation Ledger — private research, Seeker 260
name: APFSeeker_both_taps_are_reached_by_fixed_words_before_reset
title: Two reachable held pairs before the first pair write
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Paper 5 Supplement v7.33, APFOne, Source241, Arrival255, Start256, Gate258, Write259 and Drive197.
statement: Two reachable held pairs before the first pair write. Original supplied world. Comparison through the original writer, no controller or schedule axiom.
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

theorem halfRow (s : Room) :
    paidRun (reachProbe false) (captured s) (probe false s) ∧
    stable (probe false s) ∧
    outputs (probe false s) = (J (aim (headRead s) (tag s)),headRead s) := by
  obtain ⟨go,h,a,b⟩ := middle s
  have p : paidRun (nativeWord 0) (captured s) (startRow s) := hitOne 0 _
  refine ⟨combine (combine p go) (hitOne 0 _),Knock132.heldAfter 0 _ h,Prod.ext ?_ ?_⟩
  · exact (Source241.actualTurn 0 (selectedRow s).2 (h 0)).trans (congrArg J a)
  · exact (Raw243.unselected 0 1 (selectedRow s).2 (by decide)).trans b

theorem tapRun (late : Bool) (s : Room) :
    paidRun (reachProbe late) (captured s) (probe late s) ∧ stable (probe late s) := by
  cases late
  · exact ⟨(halfRow s).1,(halfRow s).2.1⟩
  · exact ⟨⟨(restAt s).1,(restAt s).2,
        (Contact249.path s).2.2.trans (enter s).2.2.1.symm⟩,(west s).2.1⟩

theorem approachRun (s : Room) (late i : Bool) :
    Executes step (approach late i) s (probe late (atTime i s)) ∧
    charge (approach late i) ⊆ keys ∧ (probe late (atTime i s)).1 = (atTime i s).1 := by
  obtain ⟨⟨go,k,e⟩,_⟩ := tapRun late (atTime i s)
  refine ⟨?_,?_,e.trans (enter _).2.2.1⟩
  · rw [approach,executes_append]
    exact ⟨_,(executes_append step _ _ _ _).mpr ⟨_,(enter s).1,(clocks s i).2.2⟩,go⟩
  · rw [approach,charge_append,charge_append,(clocks s i).1,Finset.union_empty]
    exact Finset.union_subset (enter s).2.1 k

end Seeker.Feed260
