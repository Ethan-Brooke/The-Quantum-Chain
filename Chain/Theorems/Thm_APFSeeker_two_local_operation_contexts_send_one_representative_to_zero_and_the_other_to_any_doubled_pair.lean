/-
APF Foundation Ledger — private research, Seeker 246
name: APFSeeker_two_local_operation_contexts_send_one_representative_to_zero_and_the_other_to_any_doubled_pair
title: Two algebraic local operations take the equivalent source representatives to zero and to any doubled pair
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33 Q4C, K4 row 2272, Seeker 231 and 245, records 196, 198 and 214.
statement: Two algebraic local operations take the equivalent source representatives to zero and to any doubled pair. Original world supplied. Comparisons on the declared cuts only.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_first_way_row_sum_does_not_descend_even_after_the_scale_is_forgotten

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
open Seeker.Fork240 (factors ready history)
open Seeker.Source241 (reaches)
open Seeker.Raw243 (native reset)
open Seeker.Past245
open Seeker.Loader244 (inlet)
open Seeker.Knock132 (nativeWord)
open APFSib.JointSheets
open Seeker.Sheet222 (joint)
open Seeker.Test231 (twice testWord checked finish nextCut lastCut)
open Seeker.Homes223 (toJ toN)

open APFTwoG (NumG gadd)
open APFTwoG.TwoWays (actFirst actSecond jcmul cmul opOn)

theorem off (a b : NumG) :
    localUse a b (toJ (factors false false)) = emptyJoint := by
  ext <;> simp [localUse,actFirst,actSecond,blank,emptyJoint,cmul,opOn,gadd,
    toJ,toN,factors,pairOf,TwoWays.cmul]

theorem onPair (a b : NumG) :
    localUse a b (toJ (factors true true)) =
      jcmul 2 0 (APFTwoG.TwoWays.pairOf a b) := by
  ext <;> simp [localUse,actFirst,actSecond,blank,cmul,opOn,gadd,jcmul,
    toJ,toN,factors,pairOf,TwoWays.cmul,APFTwoG.TwoWays.pairOf] <;> ring

theorem allOrNothing {T : Type} (f : Composite → T) :
    (∀ a b, f (localUse a b (toJ (factors false false))) =
      f (localUse a b (toJ (factors true true)))) ↔
    (∀ a b, f (jcmul 2 0 (APFTwoG.TwoWays.pairOf a b)) = f emptyJoint) := by
  simp only [off,onPair,eq_comm]

end Seeker.Read246
