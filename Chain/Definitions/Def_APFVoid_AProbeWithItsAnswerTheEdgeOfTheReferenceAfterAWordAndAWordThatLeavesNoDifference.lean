/-
name: APFVoid_AProbeWithItsAnswerTheEdgeOfTheReferenceAfterAWordAndAWordThatLeavesNoDifference
title: A probe with its answer, the edge of the reference after a word, and a word that leaves no difference
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 052, does the original merge on 096 forget a cancelled pair (Closet void/forget-096), 23 December 2026, 20:22. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: test, reveals, rim, flat. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_ACutOf096AfterTheContactsARuleForAControllerWithAMemoryAndAWordThatSomeHistoryAccepts
import Theorems.Thm_APFVoid_A_controller_that_sees_every_answer_the_three_paid_keys_can_give_and_keeps_any_memory_still_chooses_one_word_for_all_the_histories_delivered_to_the_same_cut_on_096

set_option autoImplicit false

noncomputable section

namespace Astra.Leak052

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

open Watch052 (Cut accepted every edge recover)

open RouteRim096 (level)

open Common048 (drift)

def test (u : W) (a : V3) (b : Bool) := u.append (.single (probe true a b))

def reveals (u v : W) (k : ℤ) := ∃ a b, level a=k ∧
  (charge (test u a b)).card=4 ∧ (charge (test v a b)).card=4 ∧
  ∀ C, (InClass C gTwo source ⟨gTwo,test u a b⟩ ↔ 4≤cap C gTwo) ∧
    ¬InClass C gTwo source ⟨gTwo,test v a b⟩

variable {x : Tape → W} {w : W}

def rim (p : Tape) (w : W) : ℤ := 6+12*(p.length:ℤ)+drift true w

def flat (x : Tape → W) (w : W) := ∀ C p q, point C ((x p).append w)=point C ((x q).append w)

end Astra.Leak052
