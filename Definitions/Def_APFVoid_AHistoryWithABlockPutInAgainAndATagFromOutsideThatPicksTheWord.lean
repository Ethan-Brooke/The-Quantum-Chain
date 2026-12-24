/-
name: APFVoid_AHistoryWithABlockPutInAgainAndATagFromOutsideThatPicksTheWord
title: A history with a block put in again, and a tag from outside that picks the word
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 052, does the original merge on 096 forget a cancelled pair (Closet void/forget-096), 23 December 2026, 20:22. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: pad, read, hides. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_ACutOf096AfterTheContactsARuleForAControllerWithAMemoryAndAWordThatSomeHistoryAccepts
import Theorems.Thm_APFVoid_A_controller_that_sees_every_answer_the_three_paid_keys_can_give_and_keeps_any_memory_still_chooses_one_word_for_all_the_histories_delivered_to_the_same_cut_on_096

set_option autoImplicit false

noncomputable section

namespace Astra.Memory052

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

open Watch052 (Cut accepted every recover)

open APFB01 (PhysicalState)

open Divide047 (profile)

variable {M : Type} {x : Tape → W}

def pad (s p : Tape) : ℕ → Tape
  | 0 => p
  | i+1 => s ++ pad s p i

def read (x : Tape → W) (tag : Tape → M) (actOn : M → W) (p : Tape) :=
  point 2 ((x p).append (actOn (tag p)))

def hides (x : Tape → W) (s : Tape) (tag : Tape → M) (actOn : M → W) :=
  ∀ p, read x tag actOn (s++p)=read x tag actOn p

variable [Fintype M]

end Astra.Memory052
