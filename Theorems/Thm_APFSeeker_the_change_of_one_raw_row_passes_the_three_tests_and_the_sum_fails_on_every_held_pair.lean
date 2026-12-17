/-
APF Foundation Ledger — private research, Seeker 246
name: APFSeeker_the_change_of_one_raw_row_passes_the_three_tests_and_the_sum_fails_on_every_held_pair
title: The actual array checks give a nonzero difference passing the three comparisons and a nonzero sum failing them
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33 Q4C, K4 row 2272, Seeker 231 and 245, records 196, 198 and 214.
statement: The recorded array checks give a nonzero difference passing the three comparisons and a nonzero sum failing them. Original world supplied. Comparisons on the declared cuts only.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_BeforeAndAfterTheSameTwoChecksAtAFixedCut

set_option autoImplicit false

namespace Seeker.Read246

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.RingTest (D readD)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open APFMark.Inside (signZ)
open Seeker.Fork240 Seeker.Source241 Seeker.Source242 Seeker.Raw243 Seeker.Past245
open Seeker.Loader244 (inlet)
open Seeker.Knock132 (nativeWord)
open APFSib.JointSheets
open Seeker.Sheet222 (joint)
open Seeker.Test231 (twice testWord checked finish nextCut lastCut)
open Seeker.Homes223 (toJ toN)

theorem paired (X : JointM) :
    difference X = productReading X ∧
    together X = ⟨(conjReading X).re,-(conjReading X).im⟩ := by
  constructor <;> ext <;>
    simp [difference,together,changeAt,commonAt,line,Test231.twice,knockFirst,knockSecond,productReading,conjReading]
  ring

theorem three (X : JointM) :
    passThree X (twice X) (knockSecond (twice X)) (twice (knockSecond (twice X))) difference := by
  refine ⟨?_,?_,?_⟩ <;> ext <;>
    simp [difference,changeAt,line,Test231.twice,knockFirst,knockSecond]
  ring

theorem both (m : Memory) :
    (∀ X, difference (knockFirst X) = ⟨0,1⟩ * difference X) ∧
    (∀ X, difference (knockSecond X) = ⟨0,1⟩ * difference X) :=
  (Test231.bothTurns m difference).mpr (three _)

theorem nonzero (m : Memory) :
    difference (joint m) ≠ 0 ∧ together (joint m) ≠ 0 := by
  obtain ⟨a,b,_⟩ := Test231.bothLive m
  rw [(paired _).1,(paired _).2]
  refine ⟨a,fun e => b ?_⟩
  have p := congrArg (fun z : GaussianInt => z.re) e
  have q := congrArg (fun z : GaussianInt => z.im) e
  ext
  · exact p
  · simpa using q

theorem other (X : JointM) : together (twice X) = together X := by
  rw [(paired _).2,(paired X).2,(Test231.twoComponents X).2]

end Seeker.Read246
