/-
APF Foundation Ledger — private research, Seeker 270
name: APFSeeker_the_change_ledger_counts_the_early_make_even_at_the_same_holding_bill
title: The original change ledger detects precisely one extra booking on the two immediate histories
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on instrument accounting, original APFOne, Raw267, Balance268, Seeker 269 and Sib 594.
statement: The original change ledger detects precisely one extra booking on the two immediate histories. Supplied original world and source. The timing is chosen.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_same_original_writer_merges_two_actual_distinct_continuation_classes
import Definitions.Def_APFOne_TheChangeLedgerOfTheOneWorldAndAWordThatMarksAPlaceAndReleasesIt

set_option autoImplicit false

namespace Seeker.Persistence270

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 jadd cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond gainPair swapJ)
open APFOne.CornerScalar (joint field num state)
open APFOne.WriterBoundary (addField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.Fork240 (history ready)
open Seeker.Source241 (written)
open Seeker.Arrival255 (src)
open Seeker.Home263 (start)
open Seeker.Order264 (cornerPath)
open Seeker.Return (satisfies cls)
open APFOne.LoadedInlet (fly)
open APFPaper6.TwoWaysGrid (gainPair)
open Seeker.Home263 (home)
open Seeker.Match128 (six)
open Seeker.Reference252 (localRing current unturned)
open Seeker.Contact249 (output headRead)
open Seeker.Origin248 (entrance)
open Seeker.RingTest (D J)

open Seeker.Raw267 (arrival here incoming reference rows)
open Seeker.FieldLap130 (afterLap lap)
open Seeker.Order264 (toCorner meet)

open Seeker.Home263 (route toStart before loops earlyWord)
open Seeker.Write259 (make)

theorem appendCount {g h k : Ctx} (w : Word Fr g h) (v : Word Fr h k) :
    changeCount gTwo (w.append v) = changeCount gTwo w + changeCount gTwo v := by
  induction w with
  | nil => simp [Word.append,changeCount]
  | cons f w ih => rw [Word.append,changeCount,changeCount,ih,Nat.add_assoc]

theorem once : changeCount gTwo make = 1 := by
  simp [make,Word.single,changeCount,TurnWriter.writer,keptFrag,TiedGrid.kf]

theorem oneMore (m : Memory) :
    changeCount gTwo (route m true true) = changeCount gTwo (route m true false) + 1 := by
  have yes : changeCount gTwo (earlyWord true) = 1 := once
  have no : changeCount gTwo (earlyWord false) = 0 := rfl
  simp only [route,toStart,before,appendCount,yes,no]
  omega

theorem ledger (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) :
    let a := route m true false
    let b := route m true true
    let f := ready (start m true false)
    history C hr (src m) a f keys 3 ∧ history C hr (src m) b f keys 3 ∧
    charge a = charge b ∧ changeCount gTwo b = changeCount gTwo a + 1 := by
  intro a b f
  obtain ⟨_,_,_,_,_,_,_,_,_,p,q,_⟩ := Remainder269.merge C hc hr m
  exact ⟨p,q,p.2.2.1.trans q.2.2.1.symm,oneMore m⟩

end Seeker.Persistence270
