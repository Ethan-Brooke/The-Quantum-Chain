/-
APF Foundation Ledger — private research, Seeker 218
name: APFSeeker_each_link_preserves_both_outgoing_weights_and_each_relay_doubles_their_sum
title: Separate heading weights follow from the existing linked tick for arbitrary quarter turn tables
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 2 Foundational Gauge Program v2.14, Seeker 097, 215 to 217 and Sib 523.
statement: Separate heading weights follow from the existing linked tick for arbitrary quarter turn tables. The links are supplied at launch in the existing quarter-turn interpretation.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_FourOutputWeightsInTheOriginalOpposedExperiment

set_option autoImplicit false

namespace Seeker.Next218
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

open APFPaper6.MarkWorld (relay)

theorem heads (L : LinksQ) (k : Fin 3) (F : Field) (p : V3) :
    north (pick k L F p) = north (relay (F (behind k p))) ∧
    south (pick k L F p) = south (relay (F (ahead k p))) :=
  ⟨(Quarter.iPow_keeps_each_part (L k (behind k p)) _).1,
    (Quarter.iPow_keeps_each_part (-(L k p)) _).2⟩

theorem doubleOut (v : Num4) : north (relay v) + south (relay v) = 2 * sizeN v := by
  simp only [sizeN,north,south,MarkWorld.relay]
  ring

theorem pureOut (v : Num4) (h : north v = 0 ∨ south v = 0) :
    north (relay v) = sizeN v ∧ south (relay v) = sizeN v := by
  rcases h with h|h
  · obtain ⟨a,b⟩ : v.r = 0 ∧ v.x = 0 := by unfold north at h; constructor <;> nlinarith
    simp [sizeN,north,south,MarkWorld.relay,a,b,add_comm]
  · obtain ⟨a,b⟩ : v.y = 0 ∧ v.z = 0 := by unfold south at h; constructor <;> nlinarith
    simp [sizeN,north,south,MarkWorld.relay,a,b,add_comm]

theorem splitAt (L : LinksQ) (k : Fin 3) (F : Field) (p : V3) :
    north (pick k L F (ahead k p)) + south (pick k L F (behind k p)) = 2 * sizeN (F p) := by
  rw [(heads ..).1,(heads ..).2]
  have a : behind k (ahead k p) = p := by fin_cases k <;> simp [ahead,behind]
  have b : ahead k (behind k p) = p := by fin_cases k <;> simp [ahead,behind]
  rw [a,b,doubleOut]

theorem zeroStep {k : Fin 3} {F : Field} {p : V3} (L : LinksQ)
    (a : F (behind k p) = zeroJ.1) (b : F (ahead k p) = zeroJ.1) :
    pick k L F p = zeroJ.1 := by
  have e (n : ZMod 4) : iPow n (relay zeroJ.1) = zeroJ.1 :=
    Function.iterate_fixed (show iTurn zeroJ.1 = zeroJ.1 from rfl) n.val
  simp only [pick,tickThrough,a,b,e]
  rfl

end

end Seeker.Next218
