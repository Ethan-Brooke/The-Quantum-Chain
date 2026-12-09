/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_TurnsMadeByRunningTheRule
title: Data for reading the running of the rule as the turns of the continuity clause: running more cycles, forwards or backwards, on the count of cycles run; a number at every place that is the same along the second and third axes; the two headings' parts of a number; and a held state with its two components carried apart by one step
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-20 20:05 HST, to this seat's question "Shall I test that reading against
 the clause's other two parts?": "yes". A direction; no ruling. The reading tested is this seat's:
 that the admissible turn of the continuity clause is what the rule does to a long wave.
 Def_APFPaper5_K3_ContinuityAtResolution (this seat, pass 44, on the author's ruling of 2026-11-14
 12:47 HST). Def_APFPaper6_TheModelLaidOnTheHeadings (pass 139). SUPPLIED by this seat: every
 definition here.
consumes_inputs: none.
standing: SUPPLIED. Bare data. It meets no declared form. No definition on file is changed. That
 running the rule is an admissible turn is NOT RULED.
statement: runMore m takes the count of cycles run to that count and m more; m below nothing is
 cycles taken backwards. runTurns is the set of all of those. alongFirst F is the number F gives to
 a place's first coordinate, the same along the second and third axes. forwardPart q is q plus
 sideOf of the first axis: twice the part of q on the heading forward along the first axis.
 backwardPart q is q less it: twice the part on the heading back. partsCarriedApart c s h is the
 held state h with component A turned back by the step (c, s) and component B turned on by it.
not_claimed: that a held state on a wave is one thing. Nothing here is derived from the inputs.
-/
import Definitions.Def_APFPaper6_ARampOfANumber
import Definitions.Def_APFPaper5_K3_ContinuityAtResolution

set_option autoImplicit false
namespace APFPaper6.TurnRule3

/-- Running `m` more cycles, on the count of cycles run. -/
def runMore (m : ℤ) (j : ℤ) : ℤ := j + m

/-- The turns made by running the rule: any whole number of cycles more, forwards or backwards. -/
def runTurns : Set (ℤ → ℤ) := {f | ∃ m : ℤ, f = runMore m}

/-- A number at every place that is the same along the second and third axes. -/
def alongFirst (F : ℤ → Num4) (x : V3) : Num4 := F x.x

/-- Twice the part of a number on the heading forward along the first axis. -/
def forwardPart (q : Num4) : Num4 := numPlus q (sideOf 0 q)

/-- Twice the part of a number on the heading back along the first axis. -/
def backwardPart (q : Num4) : Num4 := numMinus q (sideOf 0 q)

/-- A held state with component A turned back by a step and component B turned on by it. -/
def partsCarriedApart (c s : ℝ) (h : APFPaper5.K3.Held2) : APFPaper5.K3.Held2 :=
  ⟨c * h.a1 + s * h.a2, -(s * h.a1) + c * h.a2, c * h.b1 - s * h.b2, s * h.b1 + c * h.b2⟩

end APFPaper6.TurnRule3
