/-
APF Foundation Ledger — private research, Seeker 235
name: APFSeeker_both_native_recorders_produce_a_reusable_sign_in_the_second_held_place
title: Each recorded answer is the next input in the second held slot
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 154, 200 and 221, K4 row 2272, Seeker 234.
statement: Each recorded answer is the next input in the second held slot.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Definitions.Def_APFSeeker_ReuseOfOneAnswerInTwoOrdersOnHeldSigns

set_option autoImplicit false

namespace Seeker.Join235

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf thenWire)
open APFOne.OccupiedFlight (charge charge_append)
open Seeker.Domain089 (context89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Knock132 Seeker.Self232 Seeker.Keep233
open Seeker.Hand234

theorem unpackRight (a b : Signs) (diff : Bool) :
    decode (again diff a b) = result diff a b := by
  rcases a with ⟨i,j⟩
  rcases b with ⟨k,l⟩
  cases diff <;> cases i <;> cases j <;> cases k <;> cases l <;> decide

theorem outgoing (diff : Bool) (s : Room) :
    (finish diff s).1 = s.1 ∧ signAt (finish diff s) 0 = origin ∧
    signAt (finish diff s) 1 = again diff (signAt s 0) (signAt s 1) := by
  let u := code (view diff s)
  have eq : u = again diff (signAt s 0) (signAt s 1) := by
    apply Keep233.injective
    unfold u
    rw [correct,viewAnswer,unpackRight]
    rfl
  obtain ⟨a,b⟩ := layout _ _ (forms none (view diff s)).2
  change context89 (finish diff s).2 0 = APFOccupant.HeldRing.H3 at a
  change context89 (finish diff s).2 1 = stencil u at b
  have get (v : Signs) : ((stencil v).2 3,(stencil v).2 7) = v := by
    rcases v with ⟨i,j⟩
    cases i <;> cases j <;> rfl
  refine ⟨viewGrid diff s,?_,?_⟩
  · rw [signAt,a]
    rfl
  · rw [signAt,b,get,eq]

theorem normal (a b : Signs) :
    again false (spin a) b = spin (again false a b) ∧
    again false a (spin b) = spin (again false a b) := by
  rcases a with ⟨i,j⟩
  rcases b with ⟨k,l⟩
  cases i <;> cases j <;> cases k <;> cases l <;> decide

theorem ordinary (a b c : Signs) :
    result false (again false a b) c = result false a (again false b c) := by
  rcases a with ⟨i,j⟩
  rcases b with ⟨k,l⟩
  rcases c with ⟨m,n⟩
  cases i <;> cases j <;> cases k <;> cases l <;> cases m <;> cases n <;> decide

theorem positiveTies : regroup (result false) unpack := by
  intro a b c d u v h
  exact (ordinary a b c).symm.trans (h.trans (ordinary d u v))

end Seeker.Join235
