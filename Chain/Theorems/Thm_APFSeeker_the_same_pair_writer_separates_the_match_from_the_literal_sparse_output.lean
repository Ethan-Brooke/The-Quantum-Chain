/-
APF Foundation Ledger — private research, Seeker 217
name: APFSeeker_the_same_pair_writer_separates_the_match_from_the_literal_sparse_output
title: The original pair writer runs again on the reached field and fails on the proposed sparse replacement
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 2 Foundational Gauge Program v2.14, Seeker 097, 215 and 216, Sib 523.
statement: The original pair writer runs again on the reached field and fails on the proposed sparse replacement. Link data are supplied at launch. The two interpretations of the word are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoOffersToTheSamePairWriter

set_option autoImplicit false

namespace Seeker.Link217
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField zeroJ tickSecond)
open APFOne.TicksBeforePair (site)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.LoadedInlet (fly)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete home)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Prepare150 (atPhase reached knocks nextPhase)
open Seeker.Lineage091 (move91 flightWord91)
open Seeker.Mirror209 Seeker.Profile210 Seeker.Relay212 Seeker.Hands213 Seeker.Scope214
open Seeker.Return215 APFSib.MirrorNode
open Complex Matrix
open scoped ComplexConjugate
open Seeker.Mark216
open APFOne.Quarter (LinksQ StQ actQO runsQO stepQO InClassQO)
open APFOne.TurnWriter (writer writeServe)
open APFPaper6.TwoWaysGrid (onlyAtJ gainPair)
open APFPaper6.MarkGrid (ahead behind tickField)
open APFSib.Links (tickSecondThrough tickThrough trueFrom iPow iTurn)
open Seeker.Coupling (put cutQ twiceQ passage trial motion)
open Seeker.Derivation (flat flatFinish flatWrite sameWord)
open Seeker.Pair083 (named83)
open Seeker.Return (satisfies)
noncomputable section

open APFOne.TurnWriter (pairKey)

theorem homeLinked (b : Bool) :
    (unwrapped b).1.2 site site = CornerScalar.joint (0,-4) origin := by
  change twiceQ (links b) served.1.2 site site = _
  rw [ground,twiceQ,first,off b _ _ _ (by cases b <;> decide) (by cases b <;> decide)]
  exact Profile210.twoAtHome

theorem blocks (b : Bool) (L : ℕ) :
    ¬ runsQO (writer site) (offered b L) := by
  change ¬ gainPair false (placedKnock (cube L) (endpoint 2).1.2 site site) ≠ zeroJ
  apply not_not.mpr
  change gainPair false (placedKnock (cube L) (fly (fly served.1.2)) site site) = zeroJ
  rw [ground,placedKnock,if_pos (by simp [cube,site]),Profile210.twoAtHome]
  rfl

theorem secondService (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    runsQO (writer site) (linkedEnd b) ∧
    Executes stepQO (writeServe site) (linkedEnd b) (put (links b) (finished b)) ∧
    WriterBoundary.ServesAt C hr (unwrapped b) (retry b) ∧ satisfies C hr (finished b) := by
  have ok : gainPair false ((unwrapped b).1.2 site site) ≠ zeroJ := by
    rw [homeLinked]
    decide
  have paid : (retry b).1.1 (pairKey site) = true := by
    change Function.update (unwrapped b).1.1 (pairKey site) true (pairKey site) = true
    exact Function.update_self ..
  have s := (FullLinkedService.service_iff C hc hr (unwrapped b)).mpr ok
  exact ⟨ok,⟨put (links b) (retry b),⟨ok,rfl⟩,_,⟨paid,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩,s,
    s.2.2.2.2.2.1⟩

theorem repeated : doubleWord = trial.append trial := by
  rfl

end

end Seeker.Link217
