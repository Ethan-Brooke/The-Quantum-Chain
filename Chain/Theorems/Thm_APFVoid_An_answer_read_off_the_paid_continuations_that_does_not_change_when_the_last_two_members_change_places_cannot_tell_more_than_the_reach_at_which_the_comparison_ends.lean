/-
name: APFVoid_An_answer_read_off_the_paid_continuations_that_does_not_change_when_the_last_two_members_change_places_cannot_tell_more_than_the_reach_at_which_the_comparison_ends
title: An answer read off the paid continuations that does not change when the last two members change places cannot tell more than the reach at which the comparison ends
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 051, can an earlier answer survive the last member of a merge on 096 (Closet void/early-096), 23 December 2026, 20:03, in the layout of its Standalone051. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 fixed, oneSwap, order, paidTest.
note: That the answer does not change so is a premise. The word is put in once, before the last member, and is the same for all that is compared. The list of visits is made from the held experiment. No count changes. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AnAnswerThatGoesByThePaidContinuationsAlone
import Theorems.Thm_APFVoid_A_word_on_the_three_paid_keys_put_into_two_comparisons_that_end_at_the_same_reach_either_is_told_by_nothing_after_or_leaves_the_two_alike_to_every_paid_continuation
import Definitions.Def_APFVoid_WhenAWordPutInCanBeRunOnTwoComparisonsAndWhenNothingAfterTellsIt

set_option autoImplicit false

noncomputable section

namespace Astra.Swap051

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open APFOne.TurnWriter

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W)

open Lone096 (Tap Tape add play done val cell)

open Lone096.Tap

open Divide047 (point atEnd equal)

open Balance046 (together)

open JointReading096 (finalRoom)

open LineWire096 (finish)

open LiveRounds096 (three four)

open Local046 (suffix)

open TwoRouteCounts096 (probe)

open RouteRim096 (diagonal firstLap secondLap)

open TwoWaysGrid (JField tickFirst tickSecond)

open Reopen096 (Live)

open SingleReturn096 (single)

open Sweep096 (back)

open NativeGuard096 (data)

open Flight047 (R S)

open Erase047 (writes)

open Seeker.Cells151 (residual)

open Exclude051 (admits dead)

open Tail051 (move)

variable {Y : Type*}

theorem fixed {w : W} (h : dead w) {A : W → Y} (k : reads A)
    (p r q : Tape) : A (Insert051.insert w p q)=A (Insert051.insert w r q) := by
  apply k
  intro C
  apply (Divide047.paid _ _ _).mpr
  intro g u
  have e := ((Divide047.paid _ _ _).mp (h p r C)) ((move q).append u)
  unfold Insert051.insert
  simp only [Word.append_assoc] at e ⊢
  exact e

/-- Only one swap in a third comparison. The two compared runs may have
    different last members. No numerical result or direction is assumed. -/
theorem oneSwap (w : W) (pay : charge w ⊆ keys) (A : W → Y) (k : reads A)
    (p q r s t : Tape)
    (l : admits w p q) (m : admits w r s)
    (e : atEnd (q++p)=atEnd (s++r))
    (swap : A (Insert051.insert w (s++t) q)=A (Insert051.insert w (q++t) s)) :
    A (Insert051.insert w p q)=A (Insert051.insert w r s) := by
  rcases Exclude051.either w pay with wiped|keeps
  · exact (fixed wiped k p _ q).trans (swap.trans (fixed wiped k _ r s))
  · exact k _ _ (keeps _ _ _ _ l m e)

/-- A detector that reads one additional distinction must change its
    answer on every such swap, even with an arbitrarily chosen earlier list. -/
theorem order (w : W) (pay : charge w ⊆ keys) (A : W → Y) (k : reads A)
    (p q r s : Tape)
    (l : admits w p q) (m : admits w r s)
    (e : atEnd (q++p)=atEnd (s++r))
    (more : A (Insert051.insert w p q)≠A (Insert051.insert w r s)) :
    ∀ t, A (Insert051.insert w (s++t) q)≠A (Insert051.insert w (q++t) s) :=
  fun t => mt (oneSwap w pay A k p q r s t l m e) more

theorem paidTest (C : NNReal) {g : Ctx} (u : Word Fr gTwo g) :
    reads (fun w => InClass C gTwo source ⟨g,w.append u⟩) :=
  fun _ _ h => propext (((Divide047.paid _ _ _).mp (h C)) u)

end Astra.Swap051
