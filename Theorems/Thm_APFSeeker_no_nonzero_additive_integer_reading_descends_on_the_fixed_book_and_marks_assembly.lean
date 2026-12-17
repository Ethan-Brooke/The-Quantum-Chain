/-
APF Foundation Ledger — private research, Seeker 224
name: APFSeeker_no_nonzero_additive_integer_reading_descends_on_the_fixed_book_and_marks_assembly
title: Both product coordinates fail on the paid pair and additive tests vanish on the full fixed background
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, Paper 1 Supplement v9.28, Split146, Homes223.
statement: Both product coordinates fail on the paid pair and additive tests vanish on the full fixed background. The assembly is mathematical.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_registered_factor_turns_agree_for_every_assembled_joint
import Theorems.Thm_APFSeeker_two_distinct_products_on_served_histories_have_the_same_whole_paid_futures

set_option autoImplicit false

namespace Seeker.Sheets224

open LawsOfForm APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFMark.Inside (twoModulators sideAt)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open APFPaper6.TwoWaysGrid (pairF JField)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.TwoHomes145 (remote)
open Seeker.Split146 (whereAt endpoint spent)
open Seeker.Knock132 (afterMem nativeWord after)
open Seeker.Domain089 (context89)
open APFPaper5.K1.SideAndRing (held)
open APFSib.JointSheets

open Seeker.Pair083 (named83)
open Seeker.Price086 (bill86)
open Seeker.Homes223 (ready setup turned kick)
open Seeker.Split146 (pre gain key packetKey)
open Seeker.TwoHomes145 (extra)


open Seeker.First224
open Seeker.Homes223 (retag restore spectator)

open Matrix

theorem references (j : JointM) :
    scoreJM j !![1,0;0,-1] = (productReading j).re ∧
    scoreJM j !![0,1;1,0] = (productReading j).im := by
  simp [scoreJM,Fin.sum_univ_two,productReading,sub_eq_add_neg]

theorem neither (C : NNReal) (a tag : Bool) (m : Memory) :
    ∀ i : Bool, ¬ ∃ D : Room → ℤ,
      (∀ s z, Return.cls C s = Return.cls C z → D s = D z) ∧
      D (witness a tag m) = (if i then (headValue (witness a tag m)).re else
        (headValue (witness a tag m)).im) ∧
      D (finish a tag m) = (if i then (headValue (finish a tag m)).re else
        (headValue (finish a tag m)).im) := by
  intro i
  exact noPart C a tag m (fun z => if i then z.re else z.im) (by cases i <;> decide)

theorem reverse (s : Room) (f : Sheets) :
    load s (-f) = CornerScalar.state (-1,0) (load s f) := by
  refine Prod.ext (Prod.ext rfl ?_) rfl
  change assemble (-f) = CornerScalar.field (-1,0) (assemble f)
  funext p q
  apply Prod.ext <;> apply Num4.ext <;>
    simp [assemble,pack,productReading,CornerScalar.field,CornerScalar.joint,
      CornerScalar.num,TwoWays.cmul] <;> ring

/-- No preparation of arbitrary f is assumed by this statement about the assembly.
Only additivity and invariance on the restricted inputs to the decoder are used. -/
theorem additiveZero (C : NNReal) (s : Room) (R : Sheets → ℤ)
    (add : ∀ f g, R (f + g) = R f + R g)
    (respect : ∀ f g, Return.cls C (load s f) = Return.cls C (load s g) → R f = R g)
    (f : Sheets) : R f = 0 := by
  have same : R (-f) = R f := by
    apply respect
    rw [reverse]
    exact CornerScalar.physical C (-1,0) (by decide) _
  have zero := add 0 0
  rw [zero_add] at zero
  have opp := add f (-f)
  rw [add_neg_cancel] at opp
  omega

end Seeker.Sheets224
