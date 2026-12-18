/-
APF Foundation Ledger — private research, Seeker 267
name: APFSeeker_the_complete_raw_reference_allows_both_projected_answers_from_one_past
title: Both projections run from the same captured reference and even the complete marks and previous book cannot tell the answers apart
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, record 200, APFOne, Reference252, Home263 and Order264.
statement: Both projections run from the same captured reference and even the complete marks and previous book cannot tell the answers apart. Supplied original world and source. The source and native timing choices are supplied.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_full_home_pair_returns_before_any_projection_by_the_writer
import Theorems.Thm_APFSeeker_both_ordinary_incoming_pairs_have_both_exchange_parts

set_option autoImplicit false

namespace Seeker.Raw267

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

open Seeker.Order264 (cross meet clear finishLaps)
open APFMark.Inside (firstOf secondOf)
open Seeker.Reference252 (partnerOf)

theorem common (m : Memory) (i : Bool) :
    let z := meet m
    let f := firstOf z.2
    Executes step (cross m i) (src m) z ∧
    partnerOf f = secondOf z.2 ∧ unturned f = reference m ∧ current f = J (unturned f) ∧
    ∀ t, Executes step (clear.append (finishLaps t)) z (start m t false) ∧
      Executes step Coupling.motion (start m t false) (incoming m t false) ∧
      here (incoming m t false) = arrival (unturned f) t ∧
      (definite (gainPair false (here (incoming m t false))) ↔ t = true) := by
  intro z f
  obtain ⟨go,first,_,other,_,_,turn,_⟩ := originalReference m i
  have h : unturned f = reference m := congrArg unturned first
  refine ⟨go,other,h,turn,?_⟩
  intro t
  have k : here (incoming m t false) = arrival (reference m) t := beforeWrite m t false
  exact ⟨(fromContact m i t).2,Run128.sixRun _,k.trans (congrArg (fun x => arrival x t) h.symm),
    by rw [k]; exact (projected _ _).2.2.2⟩

theorem sameData (m : Memory) :
    let a := incoming m true false
    let b := incoming m false false
    a.1.1 = b.1.1 ∧ a.2 = b.2 := by
  intro a b
  have marks (t : Bool) : (incoming m t false).2 = Pair083.named83 := rfl
  have book (t : Bool) : (incoming m t false).1.1 = (fun _ => false) := by
    funext k
    by_cases h : k = Write259.key
    · subst k
      exact (Home263.initialBit m t false).1
    · exact Home263.clean m t false k h
  exact ⟨(book true).trans (book false).symm,(marks true).trans (marks false).symm⟩

/-- The entire common contact room is supplied, together with the later
book and the literal later mark forms. Neither a clock nor the later field
is given to the proposed decoder. -/
theorem noDecision (m : Memory) :
    ¬ ∃ f : Room → (TiedGrid.Rc → Bool) → Memory → Prop,
      ∀ t, let x := incoming m t false
           f (meet m) x.1.1 x.2 ↔ definite (gainPair false (here x)) := by
  rintro ⟨f,h⟩
  have k (t : Bool) : f (meet m) (incoming m t false).1.1 (incoming m t false).2 ↔
      t = true := (h t).trans ((common m true).2.2.2.2 t).2.2.2
  have a := (k true).mpr rfl
  rw [(sameData m).1,(sameData m).2] at a
  exact (show false ≠ true by decide) ((k false).mp a)

end Seeker.Raw267
