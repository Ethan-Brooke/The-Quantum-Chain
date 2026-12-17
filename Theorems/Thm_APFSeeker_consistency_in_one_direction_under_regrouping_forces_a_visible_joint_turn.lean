/-
APF Foundation Ledger — private research, Seeker 235
name: APFSeeker_consistency_in_one_direction_under_regrouping_forces_a_visible_joint_turn
title: Preserving ties in one direction forces a visible joint turn without postulating a shared turn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 154, 200 and 221, K4 row 2272, Seeker 234.
statement: Preserving ties in one direction forces a visible joint turn without postulating a shared turn.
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

theorem cancelWhenStill {A : Type} {F : Signs → Signs → A}
    (h : stable F) (s : seesHalf F)
    (g : ∀ a b, F (spin a) (spin b) = F a b) (a : Signs) : Function.Injective (F a) := by
  intro b c eq
  have m := (otherExact h s g a b a c).mp eq
  change result false a (opposite b) = result false a (opposite c) at m
  have n := rowInjective (twoStable false) (bothSeeHalf false) productTurn a m
  simpa only [flipBack] using congrArg opposite n

/-- Two tie comparisons suffice. No multiplication, injective decoder,
associative operation, equal outputs across orders or common turn is assumed. -/
theorem fromTies {A : Type} {F : Signs → Signs → A} {e : A → Signs}
    (h : stable F) (s : seesHalf F) (r : regroup F e) : diagonal F := by
  by_contra no
  have g (a b) : F (spin a) (spin b) = F a b :=
    of_not_not (fun n => no ⟨a,b,n⟩)
  have stepLeft (b c) : e (F (spin b) c) = spin (e (F b c)) := by
    apply cancelWhenStill h s g (spin origin)
    rw [g origin]
    apply r (spin origin) (spin b) c origin b c
    rw [g]
  have stepRight (b c) : e (F b (spin c)) = spin (e (F b c)) := by
    apply cancelWhenStill h s g (spin origin)
    rw [g origin]
    apply r (spin origin) b (spin c) origin b c
    rw [stepLeft,g]
  have t := stepLeft origin (spin origin)
  rw [g,stepRight] at t
  have bad (u : Signs) : u ≠ spin (spin u) := by
    rcases u with ⟨a,b⟩
    cases a <;> cases b <;> decide
  exact bad _ t

theorem everyPair {A : Type} {F : Signs → Signs → A} (h : stable F)
    (l : lost F) (d : diagonal F) (a b : Signs) : F (spin a) (spin b) ≠ F a b :=
  fun e => sumMoves a b ((classify h l).1 d _ _ _ _ |>.mp e)

theorem onPaidInputs {A : Type} {C : NNReal} {hr : Respects C} {x s : Room}
    {w : Word Fr gTwo gTwo} (p : paid C hr x w s) {F : Signs → Signs → A}
    {e : A → Signs} (h : stable F) (l : lost F) (r : seesHalf F) (u : regroup F e) :
    exactFor F false ∧ share C hr x F ∧
      ∀ (v : Word Fr gTwo gTwo) (t : Room), paid C hr x v t →
        paid C hr x (v.append both) (together t) ∧ onPair F (together t) ≠ onPair F t := by
  have d := fromTies h r u
  refine ⟨(classify h l).1 d,(reachedLaw p).mpr (togetherForces h l d).1,?_⟩
  intro v t q
  refine ⟨bothPaid q,?_⟩
  unfold onPair
  rw [(bothSigns q).1,(bothSigns q).2]
  exact everyPair h l d _ _

end Seeker.Join235
