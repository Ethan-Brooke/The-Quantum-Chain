/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-29; not gated, not reviewed)
name: APFOne_AWaysTicksAsAWordOfTheQuarterTurnOneWorldAndTheAxesTheyRunAlong
title: A way's ticks as a word of the quarter-turn one world. The axes a way's ticks run along from an axis, one after another in turn; the context a run of ticks of either way ends in; and the one world's word of n ticks of either way
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 07:40 Pacific: "can you make the small proof you mentioned?", the
 lemma named in this seat's MATCHED_READING of 07:24, point (b). The quarter-turn one world
 (Def_APFOne_TheQuarterTurnOneWorld…: actQ, actQO, stepQO); the tied grid's fragments tick1 and tick2
 (Def_APFPaper6_TheTieAsAWord); the one world's fragments (APFOne.Fr.grid); words and their execution
 (Def_APFPaper1_ContinuationWords); one way's steps run on a joint (APFOne.TubeJoint.runFirst, runSecond).
status: SUPPLIED definitions. Nothing here is a new input or a new step of the world: these name words the one world
 already has.
statement: in words.
 1. axesFrom a n: the n axes a way's ticks run along when its axis is a, each tick along the axis after the last
    (a + 1, then a + 2, and so on, modulo three).
 2. endFirst c n, endSecond c n: the grid context after n ticks of the first way, or of the second.
 3. ticksFirst b c n, ticksSecond b c n: the one world's word of n ticks of the first way, or of the second, from
    the grid context c with the marks' context b.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper1_ContinuationWords
import Definitions.Def_APFOne_TheQuarterTurnOneWorldAWaysNumberTurnedPlaceByPlaceAndTicksThatReadQuarterTurnLinks
import Definitions.Def_APFOne_TheJointUnderTheTubeFormTheMatricesOfEachClassTheWordsOfBothWaysAtAnyPlaceAndTheWeightsTheyLeave

set_option autoImplicit false

namespace APFOne.TicksAsWords

/-- 1. The axes a way's ticks run along from axis `a`: each tick along the axis after the last. -/
def axesFrom : Fin 3 → ℕ → List (Fin 3)
  | _, 0 => []
  | a, n + 1 => (a + 1) :: axesFrom (a + 1) n

/-- 2. The grid context after `n` ticks of the first way. -/
def endFirst : APFPaper6.TiedGrid.Ctx → ℕ → APFPaper6.TiedGrid.Ctx
  | c, 0 => c
  | c, n + 1 => endFirst (c.1 + 1, c.2) n

/-- 2. The grid context after `n` ticks of the second way. -/
def endSecond : APFPaper6.TiedGrid.Ctx → ℕ → APFPaper6.TiedGrid.Ctx
  | c, 0 => c
  | c, n + 1 => endSecond (c.1, c.2 + 1) n

/-- 3. The one world's word of `n` ticks of the first way. -/
def ticksFirst (b : APFOne.MCtx) : (c : APFPaper6.TiedGrid.Ctx) → (n : ℕ) →
    APFPaper1.Continuation.Word APFOne.Fr (c, b) (endFirst c n, b)
  | c, 0 => APFPaper1.Continuation.Word.nil (c, b)
  | c, n + 1 => APFPaper1.Continuation.Word.cons (APFOne.Fr.grid b (APFPaper6.TiedGrid.Fr.tick1 c))
      (ticksFirst b (c.1 + 1, c.2) n)

/-- 3. The one world's word of `n` ticks of the second way. -/
def ticksSecond (b : APFOne.MCtx) : (c : APFPaper6.TiedGrid.Ctx) → (n : ℕ) →
    APFPaper1.Continuation.Word APFOne.Fr (c, b) (endSecond c n, b)
  | c, 0 => APFPaper1.Continuation.Word.nil (c, b)
  | c, n + 1 => APFPaper1.Continuation.Word.cons (APFOne.Fr.grid b (APFPaper6.TiedGrid.Fr.tick2 c))
      (ticksSecond b (c.1, c.2 + 1) n)

end APFOne.TicksAsWords
