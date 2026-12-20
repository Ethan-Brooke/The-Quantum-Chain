/-
APF Foundation Ledger — private research, Seeker 247
name: APFSeeker_the_existing_wire_selects_one_of_the_two_full_held_readings
title: One fixed wire takes the first held sample or the later one under the listed sign
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, Source242, Past245 and Read246.
statement: One fixed wire takes the first held sample or the later one under the listed sign. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoHeldSamplesAndAChoiceMadeByTheMarks

set_option autoImplicit false

namespace Seeker.Timing247

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.RingTest (D readD rev J)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open Seeker.Fork240 (factors ready history)
open Seeker.Source241 (reaches)
open Seeker.Raw243 (native reset)
open Seeker.Past245
open Seeker.Loader244 (inlet)
open Seeker.Knock132 (nativeWord after)
open APFSib.JointSheets
open Seeker.Sheet222 (joint eqSign)
open Seeker.Test231 (twice testWord checked finish)
open Seeker.Homes223 (toJ toN)
open Seeker.Read246
open APFTwoG.TwoWays (firstOpen jcmul)
open LawsOfForm APFOccupant.AnyRings APFOccupant.RingWords
open APFMark.Inside (Wire twoModulators runWire drawCell readsCell firstOf secondOf signZ)

theorem mux (m : Memory) (x y : Expr) :
    value (drawCell twoModulators.dims m (chooseCell (.var 0) x y)) =
      if value (m.1 0) then value (drawCell twoModulators.dims m x)
      else value (drawCell twoModulators.dims m y) := by
  let a := value (m.1 0)
  let p := value (drawCell twoModulators.dims m x)
  let q := value (drawCell twoModulators.dims m y)
  change (!(!a || !p) || !(!!a || !q)) = (if a then p else q)
  cases a <;> cases p <;> cases q <;> decide

theorem picks (m : Memory) (j : Fin 9) :
    value ((firstOf (runWire twoModulators.dims takeWire m)).2 j) =
      if value (m.1 0) then value ((secondOf m).2 j) else value ((firstOf m).2 j) := by
  have e : ∀ k : Fin 9,
      (firstOf (runWire twoModulators.dims takeWire m)).2 k =
        drawCell twoModulators.dims m
          (chooseCell (.var 0) (.var (11+k.val)) (.var (2+k.val))) := by
    intro k
    fin_cases k <;> rfl
  rw [e,mux]
  fin_cases j <;> rfl

theorem selected (s : Room) :
    context89 (changed takeWire s).2 0 =
      (if value (s.2.1 0) then context89 s.2 1 else context89 s.2 0) ∧
    context89 (changed takeWire s).2 1 = context89 s.2 1 := by
  constructor
  · change readsCell (firstOf (runWire twoModulators.dims takeWire s.2)) =
      if value (s.2.1 0) then readsCell (secondOf s.2) else readsCell (firstOf s.2)
    have k := picks s.2 0
    cases h : value (s.2.1 0) <;>
      simp only [h,Bool.false_eq_true,if_false,if_true] at k <;>
      simp only [readsCell,picks,h,Bool.false_eq_true,if_false,if_true] <;>
      exact Prod.ext k rfl
  · have eq : (secondOf (runWire twoModulators.dims takeWire s.2)).2 = (secondOf s.2).2 := by
      funext j
      fin_cases j <;> rfl
    change readsCell (secondOf (runWire twoModulators.dims takeWire s.2)) = readsCell (secondOf s.2)
    unfold readsCell
    rw [eq]

end Seeker.Timing247
