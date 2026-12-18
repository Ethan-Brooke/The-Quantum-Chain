/-
APF Foundation Ledger — private research, Seeker 267
name: APFSeeker_an_early_make_changes_the_incoming_sign_status_and_keeps_the_same_complete_finish
title: Two approaches to the same original written room differ in their incoming exchange signs and in whether the board was already drawn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, record 200, APFOne, Reference252, Home263 and Order264.
statement: Two approaches to the same original written room differ in their incoming exchange signs and in whether the board was already drawn. Supplied original world and source. The source and native timing choices are supplied.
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

open Seeker.Home263 (route toStart)

theorem earlier (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (e : Bool) :
    let x := start m true e
    let v := incoming m true e
    let w := written x
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧
    Executes step (toStart m true e) (src m) x ∧
    InClass C gTwo x sameWord.val ∧ history C hr x Coupling.trial (ready x) keys 3 ∧
    Executes step Coupling.motion x v ∧
    step gTwo gTwo (TurnWriter.writer site) v w ∧
    v.1.1 Write259.key = e ∧ w.1.1 Write259.key = true ∧
    history C hr (src m) (route m true e) (ready x) keys 3 ∧
    InClass C gTwo (src m) ⟨gTwo,route m true e⟩ ∧
    cls C w = (alignTwo C hr site).carrier ∧
    (definite (here v) ↔ e = true) ∧
    w = written (start m true false) ∧ ready x = ready (start m true false) := by
  intro x v w
  obtain ⟨o,p,q,a,u,h,b,k,l,r,g,c⟩ := Home263.named C hc hr m true e
  refine ⟨o,p,q,a,u,h,Run128.sixRun x,b,k,l,r,g,c.mpr rfl,?_,?_⟩
  · unfold v
    rw [beforeWrite]
    cases e
    · exact iff_of_false (rawMixed _ _).2 (by decide)
    · exact iff_of_true ((projected _ _).2.2.2.mpr rfl) rfl
  · cases e
    · exact ⟨rfl,rfl⟩
    · exact Home263.omission m true

/-- Neither the output room nor the complete task can recover whether a
preliminary use of this very writer had filtered the input. -/
theorem noRetrodiction (m : Memory) :
    ¬ ∃ f : Room → Room → Prop, ∀ e : Bool,
      let x := start m true e
      f (written x) (ready x) ↔ definite (here (incoming m true e)) := by
  rintro ⟨f,h⟩
  have yes := h true
  have no := h false
  dsimp only at yes no
  rw [beforeWrite] at yes no
  obtain ⟨a,b⟩ := Home263.omission m true
  rw [a,b] at yes
  exact (rawMixed (reference m) true).2 (no.mp (yes.mpr
    ((projected (reference m) true).2.2.2.mpr rfl)))

end Seeker.Raw267
