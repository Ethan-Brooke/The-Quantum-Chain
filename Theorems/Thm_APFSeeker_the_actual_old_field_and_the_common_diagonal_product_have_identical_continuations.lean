/-
APF Foundation Ledger — private research, Seeker 245
name: APFSeeker_the_actual_old_field_and_the_common_diagonal_product_have_identical_continuations
title: At a common fixed cut both of the earlier real packets have the full continuation class of the diagonal product
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Source242, Raw243 and Loader244.
statement: At a common fixed cut both of the earlier real packets have the full continuation class of the diagonal product. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_old_real_products_and_the_matching_native_field_have_the_same_continuations

set_option autoImplicit false

namespace Seeker.Past245

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ gainPair tickFirst tickSecond)
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut zeroGain)
open Seeker.RingTest (D J rev readD)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open APFPaper5.K1.SideAndRing (held)
open APFMark.Inside (signZ twoModulators)
open Seeker.Fork240 Seeker.Source241 Seeker.Source242 Seeker.Raw243
open APFPaper6.MarkWorld (SideOpen relay)
open APFPaper6.MarkGrid (ahead behind tickField)
open APFPaper6.TwoWaysGrid (swapJ openSecondAt madeF madePairF)
open APFOne.CornerScalar (field joint num)
open Seeker.Coupling (height)
open Seeker.Loader244 (inlet demand light full)
open Seeker.Knock132 (afterMem nativeWord after)

theorem oldEq (C : NNReal) (m : Memory) (i : Bool) :
    Return.cls C (source m (factors i i)) = Return.cls C (source m (factors true true)) := by
  cases i
  · have e := liftBack 0 (cross true true)
    rw [reverseBoth] at e
    have fst := congrArg (fun s : Room => s.1) e
    have grid : partner (0-3) (source m (factors true true)) = source m (factors false false) :=
      Prod.ext fst rfl
    exact (congrArg (Return.cls C) grid).symm.trans (invariant _ _ _)
  · rfl

theorem diagonal : ∀ x : D,
    pairRead x x = joint (0,2) (factors true true) ∨
    pairRead x x = joint (0,-2) (factors true true) := by decide +kernel

theorem commonClass (i : Bool) (m : Memory) (z : Room) (q : Joint2) (x : D)
    (e : z.1 = (source m (factors i i)).1) (eq : q = pairRead x x) :
    ∀ C, Return.cls C z = Return.cls C ((z.1.1,inlet q),z.2) := by
  intro C
  have g : z = source z.2 (factors i i) := Prod.ext e rfl
  refine ((congrArg (Return.cls C) g).trans (oldEq C z.2 i)).trans ?_
  have eqB := congrArg Prod.fst e
  have b : z.1.1 = (source z.2 (factors true true)).1.1 := eqB
  rw [b]
  rcases diagonal x with h|h
  · exact atCut _ _ _ (0,2) rfl (eq.trans h) (by decide) C
  · exact atCut _ _ _ (0,-2) rfl (eq.trans h) (by decide) C

end Seeker.Past245
