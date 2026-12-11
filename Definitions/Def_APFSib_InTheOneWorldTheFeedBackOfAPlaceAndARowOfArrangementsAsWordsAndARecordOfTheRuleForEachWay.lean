/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-02; not gated, not reviewed)
name: APFSib_InTheOneWorldTheFeedBackOfAPlaceAndARowOfArrangementsAsWordsAndARecordOfTheRuleForEachWay
title: In the one world: the feed-back of a place of the marks, and a row of arrangements, each as a fragment and
 a one-fragment word with the state it leaves; and a record of the rule for each way from the grid's first context
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author to this seat, 2026-12-02 12:25 Pacific: "do the links and table first, then proceed with the
 one world build." The builder's one world (Def_APFOne_TheGridWorldWithTheTieAndTheWorldOfMarksInWordFormJoinedAs
 OneWorld), his feed-back and his wire of a row (Def_APFMark_WiresAndTheFeedBackInTheWorldOfMarksWithAnythingInside)
 and the tied grid's two records of the rule. Nothing here is new but the names.
status: SUPPLIED definitions. Each is a fragment or a word of the one world as the builder typed it, or the state
 such a word leaves. No form of an input is typed or proposed.
statement: in words.
 1. (feedFr, feedWord, afterFeed) The feed-back of a place of the marks into a cell off the list: as a fragment
    of the one world, as the word of that one fragment, and the state it leaves.
 2. (rowFr, rowWord, afterRow) The wire of a row of arrangements: as a fragment, as a one-fragment word, and the
    state it leaves.
 3. (ruleForEach, afterRuleForEach) From the grid's first context, a record of the rule for the first way and
    then one for the second, as a word of the one world, and the state it leaves.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheGridWorldWithTheTieAndTheWorldOfMarksInWordFormJoinedAsOneWorld
import Definitions.Def_APFMark_WiresAndTheFeedBackInTheWorldOfMarksWithAnythingInside

set_option autoImplicit false

namespace APFSib.OneHinge

open APFPaper1.Continuation APFOne

/-- The feed-back of a place of the marks into a cell off the list, as a fragment of the one world. -/
def feedFr (a : GCtx) (b : MCtx) (i : Fin (b.dims.1 + 1)) (j : Fin (b.dims.2 + 1)) : Fr (a, b) (a, b) :=
  Fr.marks a (APFMark.Words.Fr.wire b (APFMark.Inside.feedBack b i j))

/-- The word of that one fragment. -/
def feedWord (a : GCtx) (b : MCtx) (i : Fin (b.dims.1 + 1)) (j : Fin (b.dims.2 + 1)) :
    Word Fr (a, b) (a, b) := Word.cons (feedFr a b i j) (Word.nil (a, b))

/-- The state the feed-back leaves. -/
def afterFeed (a : GCtx) (b : MCtx) (i : Fin (b.dims.1 + 1)) (j : Fin (b.dims.2 + 1)) :
    St (a, b) → St (a, b) := act (feedFr a b i j)

/-- The wire of a row of arrangements, as a fragment of the one world. -/
def rowFr (a : GCtx) (b : MCtx) (row : APFMark.Places.Row b.dims.1) : Fr (a, b) (a, b) :=
  Fr.marks a (APFMark.Words.Fr.wire b (APFMark.Inside.prWire b.dims row))

/-- The word of that one fragment. -/
def rowWord (a : GCtx) (b : MCtx) (row : APFMark.Places.Row b.dims.1) : Word Fr (a, b) (a, b) :=
  Word.cons (rowFr a b row) (Word.nil (a, b))

/-- The state the wire of a row leaves. -/
def afterRow (a : GCtx) (b : MCtx) (row : APFMark.Places.Row b.dims.1) : St (a, b) → St (a, b) :=
  act (rowFr a b row)

/-- From the grid's first context, a record of the rule for the first way and then one for the second. -/
def ruleForEach (b : MCtx) : Word Fr ((0, 0), b) (((0 : Fin 3) + 1, (0 : Fin 3) + 1), b) :=
  Word.cons (Fr.grid b (APFPaper6.TiedGrid.Fr.tick1 (0, 0)))
    (Word.cons (Fr.grid b (APFPaper6.TiedGrid.Fr.tick2 ((0 : Fin 3) + 1, 0))) (Word.nil _))

/-- The state those two records of the rule leave. -/
def afterRuleForEach (b : MCtx) (x : St ((0, 0), b)) : St (((0 : Fin 3) + 1, (0 : Fin 3) + 1), b) :=
  ((x.1.1, APFPaper6.TwoWaysGrid.tickSecond ((0 : Fin 3) + 1)
    (APFPaper6.TwoWaysGrid.tickFirst ((0 : Fin 3) + 1) x.1.2)), x.2)

end APFSib.OneHinge
