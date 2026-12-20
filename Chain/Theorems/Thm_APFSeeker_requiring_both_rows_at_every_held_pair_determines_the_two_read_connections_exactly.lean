/-
APF Foundation Ledger — private research, Seeker 256
name: APFSeeker_requiring_both_rows_at_every_held_pair_determines_the_two_read_connections_exactly
title: Among all connections of the two reads to the two starts coverage and both matches characterize the diagonal
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Timing247, Contact249 and Arrival255.
statement: Among all connections of the two reads to the two starts coverage and both matches characterize the diagonal. Original supplied world. Comparison before service, no controller or schedule axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_both_timings_execute_after_the_unique_positive_read_and_only_one_matches_both_rows
import Definitions.Def_APFSeeker_NativePathsFromTheSameGridAndTheTwoStartConnections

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

theorem realize (b : Bool) : ∃ d e : D, savedBit (canonical97 d e) = b := by
  refine ⟨(true,true),(b,true),?_⟩
  rw [onMarks]
  cases b <;> rfl

theorem exactly (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (R : Bool → Bool → Prop) :
    correct C R ↔ ∀ b i, R b i ↔ b = i := by
  constructor
  · intro a b
    obtain ⟨d,e,k⟩ := realize b
    obtain ⟨⟨c,j,r,u⟩,all⟩ := a d e
    have force : ∀ i, R b i → b = i := by
      intro i hi
      have m := (admitIff C hc hr (canonical97 d e) b i).mpr k
      have z := (all b i hi m).2
      exact k.symm.trans ((bothCuts C hc hr (canonical97 d e) i).2.2.mp z)
    have h : b = c := k.symm.trans ((admitIff C hc hr _ c j).mp u)
    subst c
    have t := force j r
    subst j
    intro i
    exact ⟨force i,fun eq => (congrArg (R b) eq).mp r⟩
  · intro a d e
    let m := canonical97 d e
    refine ⟨⟨savedBit m,savedBit m,(a _ _).mpr rfl,(admitIff C hc hr m _ _).mpr rfl⟩,?_⟩
    intro b i r u
    have eq := ((admitIff C hc hr m b i).mp u).trans ((a b i).mp r)
    have h := bothCuts C hc hr m i
    exact ⟨h.2.1,h.2.2.mpr eq⟩

theorem allConnectionsServe (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (f : Bool → Bool)
    (m : Memory) : ∃! b, receipt C hr m (f b) (trial b (f b)) := by
  exact ⟨savedBit m,(runIf C hc hr m _ _).mpr rfl,
    fun b h => ((runIf C hc hr m b (f b)).mp h).symm⟩

end Seeker.Start256
