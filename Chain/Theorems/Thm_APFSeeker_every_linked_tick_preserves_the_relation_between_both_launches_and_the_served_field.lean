/-
APF Foundation Ledger — private research, Seeker 217
name: APFSeeker_every_linked_tick_preserves_the_relation_between_both_launches_and_the_served_field
title: The literal relation between the two original starts and the served field commutes through every second way tick
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 2 Foundational Gauge Program v2.14, Seeker 097, 215 and 216, Sib 523.
statement: The literal relation between the two original starts and the served field commutes through every second way tick. Link data are supplied at launch. The two interpretations of the word are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_CombiningTheTwoOriginalInputsInTheLinkedFlight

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

theorem inputs :
    served.1.2 = together (Coupling.source false) (Coupling.source true) := by
  rw [ground]
  funext p q
  unfold together Coupling.source impulse onlyAtJ
  split <;> rfl

theorem relay (x y : Num4) :
    MarkWorld.relay (blend x y) = blend (MarkWorld.relay x) (MarkWorld.relay y) := by
  simp [MarkWorld.relay,blend]
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem turn (x y : Num4) : iTurn (blend x y) = blend (iTurn x) (iTurn y) := by
  simp [iTurn,turnInPlace,qmul,blend]
  exact ⟨by ring,by ring⟩

theorem power (s : ZMod 4) (x y : Num4) :
    iPow s (blend x y) = blend (iPow s x) (iPow s y) := by
  unfold iPow
  generalize s.val = n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,turn,
      Function.iterate_succ_apply',Function.iterate_succ_apply']

theorem tick (k : Fin 3) (l : V3 → ZMod 4) (X Y : JField) :
    tickSecondThrough k l (together X Y) =
    together (tickSecondThrough k l X) (tickSecondThrough k l Y) := by
  funext p q
  simp only [tickSecondThrough,tickThrough,together,bothRows,relay,power]
  rfl

theorem pass (L : LinksQ) (X Y : JField) :
    passage L (together X Y) = together (passage L X) (passage L Y) := by
  unfold passage
  rw [tick,tick,tick]

theorem take (X Y : JField) :
    gainPair false (together X Y site site) =
    bothRows (gainPair false (X site site)) (gainPair false (Y site site)) := by
  simp [together,bothRows,gainPair,blend]

theorem law (L : LinksQ) :
    returnValue L served.1.2 =
      bothRows (returnValue L (Coupling.source false)) (returnValue L (Coupling.source true)) := by
  rw [inputs]
  unfold returnValue twiceQ
  rw [pass,pass,take]

end

end Seeker.Link217
