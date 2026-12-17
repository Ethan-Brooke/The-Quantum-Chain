/-
APF Foundation Ledger — definition node (Sib, 2026-12-16; research, record 196)
name: APFTwoG_OnTheGridOfTwoWaysAFragmentsAndAWordsFieldMapAndRecordMapOnTheTwoGaussianNumber
title: On the grid of two ways: a fragment's and a word's field map and record map, their readings, and each way's
 words as words of the world, restated on two whole Gaussian numbers per heading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 17:25 Pacific: "proceed", to Sib's question "Shall I restate the K4 and K5 ends
 on two Gaussian numbers per heading now, and answer Auditor 194A?" (the builder's tee-up of 17:17, advice (1)).
 RESTATED from
 Def_APFSib_OnTheGridOfTwoWaysAFragmentsAndAWordsFieldMapAndRecordMapTheirReadingsAndEachWaysWordsAsWordsOfTheWorld by
 the table of Def_APFTwoG_AWaysNumberAsTwoWholeGaussianNumbersOneForEachHeadingTheirSumAndWholeMultiples: Num4 ->
 NumG, nadd -> gadd, nscale -> gscale, and the namespaces that touch the number moved under APFTwoG. Changed beyond
 the table: nothing. checks/RESTATEMENT_DIFF.txt shows every line.
status: DEFINITIONS. No ruling is typed here.
statement: in words. 1. fieldOf f: what a fragment does to the field (a reading nothing, a making its making, a tick
 its tick). 2. recsOf f: what a fragment does to the records (a making draws its record; the rest nothing). 3.
 wordField W, wordRecs W: the same for a word, fragment after fragment. 4. fragReads f r: a reading finds its record
 among r; every other fragment, nothing asked. 5. ReadsPass W r: every reading along W finds its record, given the
 records r at its start and those drawn along it. 6. noField: the field that holds nothing at every pair of places. 7.
 hopsFirst, wordFirst: the first way's word of row 1569, its making at a place on a side, then a tick and a making per
 hop, as a word of the world from a context; hopsSecond, wordSecond: the same for the second way.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFTwoG_TheGridsOwnWordsAtAPairOfPlacesOnTheTwoGaussianNumber

set_option autoImplicit false

namespace APFTwoG.MoveGivenRecords

open APFPaper1.Continuation APFPaper6.TurnRule3 APFTwoG.TwoWaysGrid

/-- 1. What a fragment does to the field. -/
def fieldOf : {g h : Ctx} → Fr g h → JField → JField
  | _, _, .rd _ _ _ _, Ψ => Ψ
  | _, _, .mk _ w p s, Ψ => madeF w p s Ψ
  | _, _, .tick1 c, Ψ => tickFirst (c.1 + 1) Ψ
  | _, _, .tick2 c, Ψ => tickSecond (c.2 + 1) Ψ

/-- 2. What a fragment does to the records. -/
def recsOf : {g h : Ctx} → Fr g h → (Rc → Bool) → (Rc → Bool)
  | _, _, .rd _ _ _ _, r => r
  | _, _, .mk c w p s, r => Function.update r (recAt w c p s) true
  | _, _, .tick1 _, r => r
  | _, _, .tick2 _, r => r

/-- 3. A word's field map. -/
def wordField : {g h : Ctx} → Word Fr g h → JField → JField
  | _, _, Word.nil _, Ψ => Ψ
  | _, _, Word.cons f w, Ψ => wordField w (fieldOf f Ψ)

/-- 3. A word's record map. -/
def wordRecs : {g h : Ctx} → Word Fr g h → (Rc → Bool) → (Rc → Bool)
  | _, _, Word.nil _, r => r
  | _, _, Word.cons f w, r => wordRecs w (recsOf f r)

/-- 4. What a fragment asks of the records: a reading, its record; the rest, nothing. -/
def fragReads : {g h : Ctx} → Fr g h → (Rc → Bool) → Prop
  | _, _, .rd c w p s, r => r (recAt w c p s) = true
  | _, _, .mk _ _ _ _, _ => True
  | _, _, .tick1 _, _ => True
  | _, _, .tick2 _, _ => True

/-- 5. Every reading along a word finds its record. -/
def ReadsPass : {g h : Ctx} → Word Fr g h → (Rc → Bool) → Prop
  | _, _, Word.nil _, _ => True
  | _, _, Word.cons f w, r => fragReads f r ∧ ReadsPass w (recsOf f r)

/-- 6. The field that holds nothing at every pair of places. -/
def noField : JField := fun _ _ => zeroJ

/-- 7. The first way's hops as a word of the world: a tick, then a making, per hop. -/
def hopsFirst : (c : Ctx) → List (V3 × Bool) → WordFrom Fr c
  | c, [] => ⟨c, Word.nil c⟩
  | c, (p, s) :: rest =>
      ⟨(hopsFirst (c.1 + 1, c.2) rest).1,
        Word.cons (Fr.tick1 c) (Word.cons (Fr.mk (c.1 + 1, c.2) true p s) (hopsFirst (c.1 + 1, c.2) rest).2)⟩

/-- 7. The first way's word: its making at a place on a side, then its hops. -/
def wordFirst (c : Ctx) (p : V3) (s : Bool) (L : List (V3 × Bool)) : WordFrom Fr c :=
  ⟨(hopsFirst c L).1, Word.cons (Fr.mk c true p s) (hopsFirst c L).2⟩

/-- 7. The second way's hops as a word of the world. -/
def hopsSecond : (c : Ctx) → List (V3 × Bool) → WordFrom Fr c
  | c, [] => ⟨c, Word.nil c⟩
  | c, (q, t) :: rest =>
      ⟨(hopsSecond (c.1, c.2 + 1) rest).1,
        Word.cons (Fr.tick2 c) (Word.cons (Fr.mk (c.1, c.2 + 1) false q t) (hopsSecond (c.1, c.2 + 1) rest).2)⟩

/-- 7. The second way's word. -/
def wordSecond (c : Ctx) (q : V3) (t : Bool) (L : List (V3 × Bool)) : WordFrom Fr c :=
  ⟨(hopsSecond c L).1, Word.cons (Fr.mk c false q t) (hopsSecond c L).2⟩

end APFTwoG.MoveGivenRecords
