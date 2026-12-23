/-
APF Foundation Ledger — private research, Seeker 317
name: APFSeeker_the_raw_four_corner_sum_and_the_actual_top_block_have_a_rank_obstruction_before_folding
title: The entrywise meeting is the original integer block sum and every live top block rules out another raw product
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 231 and 231A, 232, 233, 261, 307, Sib 626 and master 36ec144.
statement: The entrywise meeting is the original integer block sum and every live top block rules out another raw product. The original world is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_sum_and_difference_of_a_sign_pair_and_its_double_turn_have_opposite_nonzero_minors

set_option autoImplicit false

namespace Seeker.Meet317

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)

open APFSib.JointSheets Seeker.Knock132

open Seeker.Sheet222
open Seeker.Self232
open Seeker.Keep233
open APFMark.Inside (signZ drawCell knockFirstWire knockSecondWire)
open Seeker.Test231

open APFOccupant.TwoOccupants APFOccupant.RankFour
open Seeker.Mixed231 (join sum4)

theorem asBlock (z w : GaussianInt) :
    block (pairM z w) = rawOf z w := rfl

theorem asSum (A : JointM) :
    block (A + twice A) = join (block A) (knockA (knockB (block A))) := by
  simp [block,twice,APFSib.JointSheets.knockFirst,APFSib.JointSheets.knockSecond,Mixed231.join,knockA,knockB]

theorem rankOne (z w : GaussianInt) : area (rawOf z w) = 0 := by
  simp [area,rawOf]
  ring

theorem rankTwo (z w : GaussianInt) :
    let q := rawOf z w
    area (join q (knockA (knockB q))) =
      (z.re^2 + z.im^2) * (w.re^2 + w.im^2) := by
  simp [area,rawOf,Mixed231.join,knockA,knockB]
  ring

theorem obstruction (a b u v : APFPaper6.TurnRule3.Num4)
    (ha : 0 < (top a).re^2 + (top a).im^2)
    (hb : 0 < (top b).re^2 + (top b).im^2) :
    let q := raw4 a b
    sum4 q (APFOccupant.RankFour.knockFirst (APFOccupant.RankFour.knockSecond q)) ≠ raw4 u v := by
  intro q h
  have e := congrArg (fun c : Raw4 => area c.b00) h
  change area (join (rawOf (top a) (top b))
    (knockA (knockB (rawOf (top a) (top b))))) = area (rawOf (top u) (top v)) at e
  rw [rankTwo,rankOne] at e
  exact (ne_of_gt (mul_pos ha hb)) e

end Seeker.Meet317
