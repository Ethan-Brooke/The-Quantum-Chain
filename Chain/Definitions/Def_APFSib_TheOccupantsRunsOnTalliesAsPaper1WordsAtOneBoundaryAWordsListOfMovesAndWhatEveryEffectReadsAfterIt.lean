/-
APF Foundation Ledger — definition node (Sib, 2026-12-16; research, record 196)
name: APFSib_TheOccupantsRunsOnTalliesAsPaper1WordsAtOneBoundaryAWordsListOfMovesAndWhatEveryEffectReadsAfterIt
title: The occupant's runs on tallies as Paper 1's words at one boundary: a word's list of moves, and what every
 effect reads after it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 14:46 Pacific: "Do them all in order" (third of four: clause 5, Prove2Me's
 congruence joined to the occupant's words). Paper 1's words and contextual equivalence (Def_APFPaper1_ContinuationWords,
 Def_APFPaper1_ContextualEquivalence); row 918's moves and readings (the K2 end on tallies).
status: DEFINITIONS. No ruling is typed here.
statement: in words.
 1. TFrag n: the occupant's moves on n rings (a knock of a ring, an exchange of rings), as Paper 1's fragments at
    one boundary.
 2. wordList: a Paper 1 word of those moves as a list, the move done last at the head, as row 918 reads a run.
 3. tallyDefd: every word is defined at every number.
 4. tallyValue: what a word leaves to be read at a number: the reading every effect gives after the word.
note: Paper 1's contextual equivalence, with these data and every word an ambient word, is the relation row 918's
 clause 7 reads (the theorem file beside this one). No lane. No claim that the transfer is forced, that the carrier
 gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Definitions.Def_APFPaper1_ContextualEquivalence
import Definitions.Def_APFSib_K2OnTalliesTheRunsAsMapsOfGaussianIntegersTheTwoEndedScoreAStatesReadingTheSizeAndTheRatioReadingOfANumber

set_option autoImplicit false

namespace APFSib.CongruenceOnTallies

open APFPaper1.Continuation APFOccupant.RingWordsSpread APFSib.K2OnTallies Matrix

/-- 1. The occupant's moves on `n` rings as Paper 1's fragments at one boundary. -/
abbrev TFrag (n : ℕ) : Unit → Unit → Type := fun _ _ => RMove n

/-- 2. A word as a list of moves, the move done last at the head. -/
def wordList {n : ℕ} : {g h : Unit} → Word (TFrag n) g h → List (RMove n)
  | _, _, Word.nil _ => []
  | _, _, Word.cons f w => wordList w ++ [f]

/-- 3. Every word is defined at every number. -/
def tallyDefd (n : ℕ) : (g : Unit) → (Fin n → GaussianInt) → WordFrom (TFrag n) g → Prop := fun _ _ _ => True

/-- 4. What a word leaves to be read at a number: the reading every effect gives after it. -/
def tallyValue (n : ℕ) : (g : Unit) → WordFrom (TFrag n) g → (Fin n → GaussianInt) →
    (Matrix (Fin n) (Fin n) GaussianInt → ℤ) := fun _ w x E => readZ (ractZ (wordList w.2) *ᵥ x) E

end APFSib.CongruenceOnTallies
