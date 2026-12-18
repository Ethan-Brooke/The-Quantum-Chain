/-
APF Foundation Ledger — private research, Seeker 276
name: APFSeeker_every_typed_word_has_a_version_skipping_just_the_early_reads
title: Every typed continuation has a version with the original make and all later steps left in place
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Choice273, Request274 and Prepare275.
statement: Every typed continuation has a version with the original make and all later steps left in place. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_a_parallel_contact_is_exactly_a_read_or_a_make_at_that_key

set_option autoImplicit false

namespace Seeker.Before276

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond swapJ gainPair)
open APFPaper6.MarkGrid (tickField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Return (satisfies cls)
open APFOne.FieldContinuation (Tree answer terminal)
open Seeker.Source241 (written)
open Seeker.Fork240 (ready history)
open Seeker.Arrival255 (src)
open Seeker.Past245 (W)
open Seeker.Witness271 (four slot back inlet carry crossed lower low)
open Seeker.Fork240 (hops joined both endRoom finish close takeSide after first singleTest
  test readBoth entry check pos keeps readIff firstRun keptTask notPair freeHops)
open Seeker.Home263 (start toStart)
open Seeker.Home263 (outputField)
open Seeker.Raw267 (reference)
open Seeker.Contact272 (front atFirst atSecond checkTwo firstDone)
open Seeker.Choice273 (parallelRead parallelMake parallelTest parallelKey backHome returnFlight)
open APFPaper6.TwoWays (Joint2)
open Seeker.FieldLap130 (lap afterLap)
open Seeker.TickOrbit101 (tick clock)
open Seeker.Witness271 (atGate selected stamp)
open Seeker.Request274 (base packet secondLow secondCarry secondCross liftWay pickup seedWord
  planted bit paid approach response target request)
open Seeker.Match128 (six)
open Seeker.RingTest (D)
open Seeker.Home263 (lapOne)
open TwoWaysGrid (madeFirstF pairOpen)
open Seeker.Prepare275 (reads uses requiresOld finishAt trial bill historyAt gap respects
  identical early late criterion reunite)
open Seeker.Prepare275 (amount full final)

theorem build {g k : Ctx} (w : Word Fr g k) : ∃ v, Skip w v := by
  induction w with
  | nil g => exact ⟨_,Skip.nil g⟩
  | @cons g h k f w ih =>
    obtain ⟨v,hv⟩ := ih
    by_cases u : uses f
    · rcases (contacts f).mp u with r | p
      · have e := atRead f r
        subst h
        exact ⟨_,Skip.drop f r hv⟩
      · exact ⟨_,Skip.stop f w p⟩
    · exact ⟨_,Skip.keep f u hv⟩

theorem clean {g k : Ctx} {w v : Word Fr g k} (t : Skip w v) :
    ¬ requiresOld v ∧ (remakes v ↔ remakes w) := by
  induction t with
  | nil => exact ⟨not_false,Iff.rfl⟩
  | drop f r _ ih =>
    rw [remakes,or_iff_right (exclusive f r)]
    exact ih
  | keep f n _ ih =>
    have nr : ¬reads f := fun r => n ((contacts f).mpr (Or.inl r))
    simp only [requiresOld,remakes,ih.2]
    exact ⟨fun h => ih.1 (h.resolve_left nr).2,trivial⟩
  | stop f w p =>
    refine ⟨?_,Iff.rfl⟩
    rw [requiresOld]
    exact fun h => h.elim (fun r => exclusive f r p)
      (fun q => q.1 ((contacts f).mpr (Or.inr p)))

end Seeker.Before276
