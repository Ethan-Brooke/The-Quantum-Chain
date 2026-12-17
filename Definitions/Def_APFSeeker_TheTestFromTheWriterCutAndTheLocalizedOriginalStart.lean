/-
APF Foundation Ledger — private research, Seeker 241
name: APFSeeker_TheTestFromTheWriterCutAndTheLocalizedOriginalStart
title: The writer cut test and the prescribed initial memory with an arbitrary local field
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, FirstPairRecord, Homes223 and Seeker 240.
statement: The writer cut test and the prescribed initial memory with an arbitrary local field. The world and its designated carrier are supplied.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_a_fourth_address_is_necessary_and_sufficient_to_distinguish_the_two_source_pairings
import Theorems.Thm_APFSeeker_the_two_signs_arrive_together_from_the_original_service_and_the_next_test_reads_their_relative_orientation

set_option autoImplicit false

namespace Seeker.Source241

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ gainPair)
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut zeroGain)
open Seeker.Fork240

/-- The test starts right here. It does not carry any prefix as part of its word. -/
def query := hops.append probe
noncomputable def initial (j : Joint2) : Room :=
  LoadedInlet.blank named83 (onlyAtJ site site j)
/-- This is only a state expression until the step guard is proved. -/
def written (x : Room) : Room := act (TurnWriter.writer site) (Match128.six x)
def opposed (j : Joint2) : Prop := j.2.r = -j.1.y ∧ j.2.x = -j.1.z
def alive (j : Joint2) : Prop := (j.1.y,j.1.z) ≠ ((0,0) : ℤ × ℤ)
/-- The same trial, its entire paid history, and the designated first-write class. -/
def reaches (C : NNReal) (hr : Respects C) (x : Room) : Prop :=
  InClass C gTwo x sameWord.val ∧
  history C hr x Coupling.trial (ready x) keys 3 ∧
  step gTwo gTwo (TurnWriter.writer site) (Match128.six x) (written x) ∧
  Return.cls C (written x) = (alignTwo C hr site).carrier

end Seeker.Source241
