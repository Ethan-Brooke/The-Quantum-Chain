/-
APF Foundation Ledger — private research, Seeker 202
name: APFSeeker_the_old_diagonal_writer_returns_the_two_home_history_to_a_single_occupied_entry
title: An actual earlier make supplies the sixth key and the old pair writer reloads the common flight
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 200 and 201, original tied grid, pair writers and Sib's two-member relay.
statement: An actual earlier make supplies the sixth key and the old pair writer reloads the common flight. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TwoRelayFamiliesWithOneBookAndTheMakingAfterTheyMeet

set_option autoImplicit false

namespace Seeker.Shared202

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond)
open APFPaper6.MarkGrid (ahead behind)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (gainPair madePairF)
open Seeker.Clock200 Seeker.Flanks201

theorem overwrite {x : Room} {p : V3} {F G : JField}
    (onBit : x.1.1 (pairKey p) = true) (hit : gainPair false (F p p) ≠ zeroJ)
    (eq : madePairF p false F = G) :
    step gTwo gTwo (writer p) (carry x F) (carry x G) := by
  refine ⟨hit,?_⟩
  change ((x.1.1,G),x.2) =
    ((Function.update x.1.1 (pairKey p) true,madePairF p false F),x.2)
  have h : Function.update x.1.1 (pairKey p) true = x.1.1 := by
    funext k
    by_cases a : k = pairKey p
    · rw [a,Function.update_self,onBit]
    exact Function.update_of_ne a ..
  rw [eq,h]

theorem paidP : other.1.1 fifthKey = true := by
  change Function.update s3.1.1 fifthKey true fifthKey = true
  exact Function.update_self ..

theorem paidH : other.1.1 (pairKey hub) = true :=
  fifthEntry hub (Or.inr (Or.inr rfl))

theorem backAtHub :
    gainPair false (right extraField hub hub) = atom (-32) 0 0 0 := by
  decide +kernel

theorem reloaded : step gTwo gTwo (writer hub) otherEnd ready := by
  apply overwrite (F := right extraField) paidH
  · rw [backAtHub]
    decide
  · rw [madePairF,backAtHub]
    rfl

theorem initial {s : Bool} (e : Executes step Coupling.trial (launch s) s0) :
    Executes step reload (launch s) ready := by
  have g := (executes_append step _ _ _ _).mpr ⟨s3,pathRuns e,runFifth s3 field3⟩
  have p : Executes step extraPath (launch s) other :=
    (executes_append step _ _ _ _).mpr ⟨other,g,fifthReads⟩
  have w : Executes step otherWord (launch s) otherEnd :=
    (executes_append step _ _ _ _).mpr ⟨other,p,realDifference.1⟩
  exact (executes_append step otherWord (.single (writer hub)) _ _).mpr
    ⟨otherEnd,w,ready,reloaded,rfl⟩

end Seeker.Shared202
