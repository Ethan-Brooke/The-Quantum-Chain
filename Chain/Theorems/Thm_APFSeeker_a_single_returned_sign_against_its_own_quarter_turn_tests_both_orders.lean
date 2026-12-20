/-
APF Foundation Ledger — private research, Seeker 235
name: APFSeeker_a_single_returned_sign_against_its_own_quarter_turn_tests_both_orders
title: One repeated input suffices when the two orders are compared in the same answer space
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 154, 200 and 221, K4 row 2272, Seeker 234.
statement: One repeated input suffices when the two orders are compared in the same answer space.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Theorems.Thm_APFSeeker_consistency_in_one_direction_under_regrouping_forces_a_visible_joint_turn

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

/-- On the candidate contrary to visibility every self-pair is constant.
The input for the check is one turn from the sign that constant returns. -/
theorem singleTest {A : Type} {F : Signs → Signs → A} (e : A → Signs)
    (h : stable F) (s : seesHalf F) :
    let q := e (F origin origin)
    let a := spin q
    F (e (F a a)) a = F a (e (F a a)) → diagonal F := by
  intro q a eq
  by_contra no
  have g (b c) : F (spin b) (spin c) = F b c := of_not_not (fun n => no ⟨b,c,n⟩)
  have const : F a a = F origin origin :=
    cycleThrough (fun b => F b b = F origin origin)
      (fun b k => (g b b).trans k) origin rfl a
  rw [const] at eq
  change F q (spin q) = F (spin q) q at eq
  exact halfEvery h s q (spin q) ((g (spin q) q).trans eq.symm)

/-- Regrouping is sufficient with any one common reuse map. Even
a non-injective common map cannot save the difference reading. -/
theorem noCommonDecoder (e : GaussianInt → Signs) :
    ¬ regroup (result true) e := by
  intro u
  obtain ⟨a,b,n⟩ := fromTies (twoStable true) (bothSeeHalf true) u
  exact n (differenceStays a b)

theorem trueAlongWay {A : Type} {F : Signs → Signs → A} {e : A → Signs}
    (k : ∀ a b c, F (e (F a b)) c = F a (e (F b c))) : regroup F e := by
  intro a b c d u v eq
  exact (k a b c).symm.trans (eq.trans (k d u v))

/-- An associative path law would be enough given a binding of the
*actual* two reads to the same product of paths and the same reuse map. -/
theorem pathBinding {A P : Type} {F : Signs → Signs → A} {e : A → Signs}
    (join : P → P → P) (encode : Signs → P) (observe : P → A)
    (assoc : ∀ a b c, join (join a b) c = join a (join b c))
    (pair : ∀ a b, F a b = observe (join (encode a) (encode b)))
    (reuse : ∀ a b, encode (e (F a b)) = join (encode a) (encode b)) :
    regroup F e := by
  apply trueAlongWay
  intro a b c
  rw [pair (e (F a b)) c,pair a (e (F b c)),reuse,reuse,assoc]

end Seeker.Join235
