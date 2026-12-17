/-
APF Foundation Ledger — private research, Seeker 219
name: APFSeeker_the_matched_native_word_alone_can_finish_and_keep_both_original_and_new_records
title: On the same reached cut exactly the matching receiver word executes and keeps both new records
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 2 Foundational Gauge Program v2.14, Seeker 097, 215 to 218 and Sib 529.
statement: On the same reached cut exactly the matching receiver word executes and keeps both new records. The links are supplied at launch in the existing quarter-turn interpretation.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_opposed_row_selects_exactly_one_forward_outlet_after_the_two_mixtures
import Theorems.Thm_APFSeeker_the_two_fresh_lookups_retain_their_bits_and_the_complete_record_union

set_option autoImplicit false

namespace Seeker.Join219
open Seeker.Link217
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

open Seeker.Relay211 (firstFour nextTwo rowsOf)
open APFOne.SibsCarryingByComplexMultiples (add4)
open APFOne.AWaysCarrying (tick_add)
open APFPaper6.MarkGrid (onlyAt)

theorem take (a : Bool) : Executes stepQO (branch a a) ten (received a a) := by
  obtain ⟨r,s,_⟩ := kept a a
  exact ⟨_,⟨canSelect a,rfl⟩,_,⟨r,rfl⟩,_,⟨trivial,rfl⟩,
    _,⟨(switch a a).mpr rfl,rfl⟩,_,⟨s,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

theorem must {a b : Bool} {y : StQ gTwo} (run : Executes stepQO (branch a b) ten y) :
    a = b := by
  obtain ⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩,_,⟨_,rfl⟩,_,⟨h,_⟩,_⟩ := run
  exact (switch a b).mp h

theorem actual (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (f a b : Bool) :
    (∃ v, Executes stepQO (observed a b) (start f) v) ↔ a = b := by
  have lead := (through C hc hr f).1
  constructor
  · rintro ⟨v,h⟩
    obtain ⟨x,t,later⟩ := (executes_append stepQO stem (branch a b) _ _).mp h
    have eq := uniqueEnd stem t lead
    subst x
    exact must later
  · rintro rfl
    exact ⟨_,(executes_append stepQO stem (branch a a) _ _).mpr ⟨_,lead,take a⟩⟩

theorem admitted (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (f a b : Bool) :
    InClassQO C gTwo (start f) ⟨gTwo,observed a b⟩ ↔ a = b ∧ 5 ≤ cap C gTwo := by
  have e := (wholeCost a b).2.1
  change ((∃ v, Executes stepQO (observed a b) (start f) v) ∧ calibration gTwo (charge (observed a b)) ≤ cap C gTwo) ↔ _
  rw [e]
  exact and_congr (actual C hc hr f a b) Iff.rfl

end

end Seeker.Join219
