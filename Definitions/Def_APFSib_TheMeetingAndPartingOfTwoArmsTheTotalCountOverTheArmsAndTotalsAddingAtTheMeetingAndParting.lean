/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_TheMeetingAndPartingOfTwoArmsTheTotalCountOverTheArmsAndTotalsAddingAtTheMeetingAndParting
title: The meeting and parting of two arms, the total count over the arms, and totals adding at the meeting and
 parting
inputs_revision: 2026-11-28.1. FOUNDATION_INPUTS is not consumed. No declared form is used.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author's "proceed" of 2026-12-03, 10:11 Pacific. This seat's setting of 10:07
 (APFSib.ChainJoined). The relay route of rows 277, 278 and 281, where a score that adds across the corners and
 is doubled by each way's relay meets the parallelogram law; this file is of a kind with it and is not compared
 with it line by line.
status: SUPPLIED definitions, chosen by this seat. The meeting and parting is one real table: after it the first
 arm holds the two numbers added and the second holds the first less the second.
statement: in words. Defined: meetAndPart: The meeting and parting. After it the first arm holds the two arms'
 numbers added, and the second holds the first arm's number less the second's. totalCount: The total count over
 the two arms. firstAlone: What is held with the first arm's number alone. secondAlone: What is held with the
 second arm's number alone. TotalsAddAtTheMeetingAndParting: Totals add at the meeting and parting. The total
 count after the meeting and parting is the total with the first arm's number alone, added to the total with the
 second arm's alone. What the meeting gains, the parting loses.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TwoArmsEachHoldingATwoPartNumberTheCommonKnockTheCountsAfterAProcessAsEffectsAndTheirReadings

set_option autoImplicit false

namespace APFSib.ChainJoined

open Matrix

/-- **The meeting and parting.** After it the first arm holds the two arms' numbers added, and the second
holds the first arm's number less the second's. -/
def meetAndPart : Proc := !![1, 0, 1, 0; 0, 1, 0, 1; 1, 0, -1, 0; 0, 1, 0, -1]

/-- The total count over the two arms. -/
def totalCount (S : ℝ × ℝ → ℝ) (v : Held) : ℝ := S (arm₁ v) + S (arm₂ v)

/-- What is held with the first arm's number alone. -/
def firstAlone (w : Held) : Held := ![w 0, w 1, 0, 0]

/-- What is held with the second arm's number alone. -/
def secondAlone (w : Held) : Held := ![0, 0, w 2, w 3]

/-- **Totals add at the meeting and parting.** The total count after the meeting and parting is the total
with the first arm's number alone, added to the total with the second arm's alone. What the meeting gains,
the parting loses. -/
def TotalsAddAtTheMeetingAndParting (S : ℝ × ℝ → ℝ) : Prop :=
  ∀ w : Held, totalCount S (meetAndPart *ᵥ w) =
    totalCount S (meetAndPart *ᵥ firstAlone w) + totalCount S (meetAndPart *ᵥ secondAlone w)

end APFSib.ChainJoined
