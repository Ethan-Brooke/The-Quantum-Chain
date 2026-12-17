/-
APF Foundation Ledger — private research, Seeker 217
name: APFSeeker_changing_the_flat_input_before_the_writer_still_cannot_give_the_sparse_pair
title: Any prior room and every executable suffix fail the same paired test if the original flat writer intervenes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 2 Foundational Gauge Program v2.14, Seeker 097, 215 and 216, Sib 523.
statement: Any prior room and every executable suffix fail the same paired test if the original flat writer intervenes. Link data are supplied at launch. The two interpretations of the word are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_ThreeSignedEdgesOfTheOriginalQuarterTurnTrial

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

theorem reset {x y : Room} (e : Executes step trial x y) : Seeded gTwo.1.2 y.1.2 := by
  obtain ⟨z,_,w,⟨_,rfl⟩,tail⟩ := (executes_append step motion (writeServe site) _ _).mp e
  apply anyRun _ tail
  apply Seeded.seed
  refine ⟨site,?_⟩
  intro p q n
  change onlyAtJ site site (gainPair false (z.1.2 site site)) p q = zeroJ
  simp [onlyAtJ,n]

theorem anyPreparation {x y : Room} {t : Ctx} {z : St t}
    (w : Word Fr gTwo t) (e : Executes step trial x y) (run : Executes step w y z)
    {L : ℕ} (h : 3 ≤ L) {d : ℂ} (n : d ≠ 0) :
    reportAt (sampleRow z) id mode ≠ d • reportAt (sparse L) id mode :=
  pairOnly h n (Mark216.flat (anyRun w run (reset e)) baseAndShift.1 baseAndShift.2).2

end

end Seeker.Link217
