/-
APF Foundation Ledger — private research, Seeker 270
name: APFSeeker_the_placed_sign_test_at_both_raw_cuts_preserves_the_original_trial_and_bill
title: The placed sign test at both raw cuts preserves the original trial and bill
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on instrument accounting, original APFOne, Raw267, Balance268, Seeker 269 and Sib 594.
statement: The placed sign test at both raw cuts preserves the original trial and bill. Supplied original world and source. The timing is chosen.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_no_nonzero_world_multiplier_survives_at_the_served_preparations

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

theorem worldTest (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i t : Bool) :
    let x := start m t false
    let u := incoming m t false
    let w := written x
    let path := Balance268.through m i t
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧
    InClass C gTwo x sameWord.val ∧ history C hr x Coupling.trial (ready x) keys 3 ∧
    Executes step Coupling.motion x u ∧ step gTwo gTwo (TurnWriter.writer site) u w ∧
    history C hr (src m) path (ready x) keys 3 ∧ InClass C gTwo (src m) ⟨gTwo,path⟩ ∧
    (∀ k : ℤ, k ≠ 0 → five x.1.2 k ∧ five u.1.2 k) := by
  intro x u w path
  obtain ⟨o,p,q,_,_,_,_,_,_,a,b,c,d,_,_,e,f,_⟩ := Balance268.trial C hc hr m i t
  obtain ⟨j,r⟩ := bothCuts m t
  exact ⟨o,p,q,a,b,c,d,e,f,fun k hk => ⟨noFive t _ j k hk,noFive t _ r k hk⟩⟩

end Seeker.Persistence270
