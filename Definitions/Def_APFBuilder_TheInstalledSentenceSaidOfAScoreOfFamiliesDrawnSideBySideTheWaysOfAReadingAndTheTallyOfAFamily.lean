/-
name: APFBuilder_TheInstalledSentenceSaidOfAScoreOfFamiliesDrawnSideBySideTheWaysOfAReadingAndTheTallyOfAFamily
title: The installed sentence said of a score of families drawn side by side, the ways of a reading, and the tally of a family
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, session EthanBrooke-01WrrBvu, 22 December 2026, on Auditor 278 and the author's word of 08:01 Pacific:
 "No, I want k1 discharged, let's finish this"; research, carried under record 196.
status: definitions only.
statement: in words.
 1. ReadsSideBySide: a member by itself reads as it does, and two families drawn side by side add, as tests and as preparations.
 2. sumScore: the members' scores added up.
 3. wayRead: the one way that a reading holds on each ring.
 4. tallyRead: how often each way is drawn in a family.
 5. seen: what a record sees of a number.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_AContextOfAnyNumberOfHeldRingsItsWaysAFamilyItsTallyAndItsNumberOneGaussianNumberForEachRing
import Definitions.Def_APFOriented_OrientedMultiplicityMarksDrawnSideBySideAddAndAMarkBesideItsReverseLeavesNothingACandidateBasementSentence
import Definitions.Def_APFAuditor_AScoreOfListsOfClassesThatAddsInEachRole
import Theorems.Thm_APFAuditor_K1_as_Paper_5_asks_it_on_the_original_records_of_any_occupant_of_B06_from_its_sentences_1_to_4_7_and_9_and_a_test_for_a_proposed_merge

set_option autoImplicit false

namespace APFBuilder.K1Families

open APFPaper5.K1 APFBuilder.K1Closed APFSib.K1OnRecords APFSib.K1OnNRings APFAuditor.Paid278 APFOriented

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFOccupant.AnyRings

open APFPaper1.Continuation APFPaper1.Source APFB06 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish

variable {Q : Type*} {n : ℕ}

/-- **1.** The installed sentence, said of a score of families: "a record of a family that keeps no record of its members
reads the family's ways ... marks of one kind drawn side by side add". A member by itself reads as it does, and two families
drawn side by side add, as tests and as preparations. -/
structure ReadsSideBySide (s : Q → Q → ℝ) (S : List Q → List Q → ℝ) : Prop where
  member : ∀ e p, S [e] [p] = s e p
  tests : ∀ L L' M, S (L ++ L') M = S L M + S L' M
  preps : ∀ L M M', S L (M ++ M') = S L M + S L M'

/-- **2.** The members' scores added up. -/
noncomputable def sumScore (s : Q → Q → ℝ) (L M : List Q) : ℝ := (L.map fun e => (M.map (s e)).sum).sum

/-- **3.** The one way that a reading holds on each ring. -/
def wayRead (o : Outs n) : WayN n → ℤ := fun v => if o (v.1, false) = v.2.1 ∧ o (v.1, true) = v.2.2 then 1 else 0

/-- **4.** The tally of a family: how often each way is drawn in it. -/
def tallyRead (read : Q → Outs n) (L : List Q) : WayN n → ℤ := (L.map fun q => wayRead (read q)).sum

/-- What a record sees of a number: the coordinates of the outputs that are party to it, added up. -/
noncomputable def seen {W : Type*} (mark : Fin n × Bool → W → Bool) (z : Fin n → ℂ) (a : W) : ℝ :=
  ∑ i, outCoord z i * ind (mark i a)

end APFBuilder.K1Families
