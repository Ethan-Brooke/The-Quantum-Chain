/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_TheTurnAsAWord
title: The turn in place as a word of one fragment that keeps no record, in one context, with the eight sides listed
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_PatternOfSides, Def_APFPaper6_PartsWithoutSides. The pull-back seat's
 Def_APFPaper5_K2_RecordedSideStill, Def_APFPaper5_K2_RecordedClass and Def_APFPaper1_KeptByFragments
 (its bundle v53, read first; carried into this tree with their bytes unchanged). The author's
 "good,proceed" of 2026-11-19 22:20 HST.
status: SUPPLIED. A test set-up of this seat's: one context, one fragment that runs as the turn in place
 and keeps no record, the eight sides read as the listed distinctions. It is built to be checked against
 the pull-back seat's typed form of B06's twelfth sentence. It is not offered as the grid world's
 reading: the theorem file shows it breaks that sentence.
statement: turnStep says the one fragment runs from a pair to its turn in place. turnKeepsNoRecord says
 the fragment keeps no record. sidesRead reads the eight sides at the one context. allSidesListed lists
 all eight. oneTurnWord is the word of one fragment. recordedOfAPair is what is recorded of a pair, in
 the spine path's sense, for the book of own records.
-/
import Definitions.Def_APFPaper6_PatternOfSides
import Definitions.Def_APFPaper6_PartsWithoutSides
import Definitions.Def_APFPaper5_K1_PartyScore
import Definitions.Def_APFPaper5_K2_RecordedSideStill

set_option autoImplicit false
open APFPaper1.Continuation

namespace APFPaper6.TurnRule3

/-- The one fragment runs from a pair to its turn in place. -/
def turnStep : (g h : Unit) → Unit → SidedPair → SidedPair → Prop :=
  fun _ _ _ x y => y = turnSided x

/-- The fragment keeps no record. -/
def turnKeepsNoRecord : (g h k : Unit) → Unit → Finset (Fin 8) := fun _ _ _ _ => ∅

/-- The eight sides, read at the one context. -/
def sidesRead : (g : Unit) → Fin 8 → SidedPair → Bool := fun _ => sideOfPart

/-- All eight sides are listed. -/
def allSidesListed : (g : Unit) → Finset (Fin 8) := fun _ => Finset.univ

/-- The word of one fragment. -/
def oneTurnWord : Word (fun _ _ : Unit => Unit) () () := Word.cons () (Word.nil ())

/-- What is recorded of a pair, in the spine path's sense, for the book of own records: the records its
held family keeps. -/
def recordedOfAPair (ψ : SidedPair) : Fin 8 → ℝ :=
  APFPaper5.K2.recordedClass (APFPaper5.K1.keepsB ownRecordMark noJointRecord) sideOfPart Finset.univ ψ

end APFPaper6.TurnRule3
