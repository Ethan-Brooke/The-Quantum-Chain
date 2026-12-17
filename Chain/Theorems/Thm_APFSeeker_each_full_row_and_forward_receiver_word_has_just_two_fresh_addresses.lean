/-
APF Foundation Ledger — private research, Seeker 219
name: APFSeeker_each_full_row_and_forward_receiver_word_has_just_two_fresh_addresses
title: The two records are fresh and distinct and both rereads retain the whole task at five addresses
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 2 Foundational Gauge Program v2.14, Seeker 097, 215 to 218 and Sib 529.
statement: The two records are fresh and distinct and both rereads retain the whole task at five addresses. The links are supplied at launch in the existing quarter-turn interpretation.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheCommonArrivalAndTheTwoSerialReceiverTests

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

theorem different (a b : Bool) : rowTag a ≠ faceTag b := by
  cases a <;> cases b <;> decide

theorem fresh (a b : Bool) :
    ten.1.1.1 (rowTag a) = false ∧ ten.1.1.1 (faceTag b) = false ∧
    rowKey a ∉ keys ∧ faceKey b ∉ keys ∧ rowKey a ≠ faceKey b := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · change decide (rowTag a = pairKey site) = false
    cases a <;> decide
  · change decide (faceTag b = pairKey site) = false
    cases b <;> decide
  · change rowKey a ∉ resource gTwo (pKeepTwo site).val
    rw [ServingMotion.original_records]
    simp [rowKey,rowTag,TiedGrid.wayRec,TiedGrid.pairRec,inlE,inrE]
  · change faceKey b ∉ resource gTwo (pKeepTwo site).val
    rw [ServingMotion.original_records]
    simp [faceKey,faceTag,TiedGrid.wayRec,TiedGrid.pairRec,inlE,inrE]
  · exact fun h => different a b (Sum.inl.inj h)

theorem newKeys (a b : Bool) : charge (branch a b) = {rowKey a, faceKey b} := by
  simp [branch,selectRowAt,readRow,onZ,detect,reread,onX,charge,keptByFragments,keptFrag,
    TiedGrid.kf,inlE,rowKey,faceKey,rowTag,faceTag]

theorem stays (C : NNReal) (hr : Respects C) (h : satisfies C hr served) (a b : Bool) :
    satisfies C hr (receiver a b) := by
  intro t ht
  have ok := h t ht
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
  change d.val served = true at ok
  change d.val (receiver a b) = true
  rcases Finset.mem_insert.mp hd with eq | inside
  · subst d
    change served.1.1 (pairKey site) = true at ok
    change Function.update (Function.update served.1.1 (rowTag a) true)
      (faceTag b) true (pairKey site) = true
    rw [Function.update_of_ne (show pairKey site ≠ faceTag b from by cases b <;> decide),
      Function.update_of_ne (show pairKey site ≠ rowTag a from by cases a <;> decide)]
    exact ok
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp inside
    change Fin 2 at i
    fin_cases i <;> exact ok

end

end Seeker.Join219
