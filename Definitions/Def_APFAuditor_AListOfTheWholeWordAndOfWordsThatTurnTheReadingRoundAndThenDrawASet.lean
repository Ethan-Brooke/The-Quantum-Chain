/-
name: APFAuditor_AListOfTheWholeWordAndOfWordsThatTurnTheReadingRoundAndThenDrawASet
title: A list of the whole word, and of words that turn the reading round and then draw a set
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 280, Closet auditor/280-718a96cc, 22 December 2026, on MSG builder 614 and 615; research, carried under record 196.
status: definitions only.
statement: in words.
 1. rev, menu, P, base, rot: the words, the list, its protocols, and the two kinds of them.
 2. K, A, V, J, exactPart: the records kept, what suffices, what is used, the joint class, and drawing exactly, for this list.
 3. old: a protocol of this list as one of the rebuilt occupant's own.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFBuilder_on_every_occupant_of_B06_in_held_rings_K1s_classes_are_the_original_objects_and_each_score_is_the_bill_of_a_protocol_that_draws_what_two_objects_have_alike

set_option autoImplicit false

namespace APFAuditor.List280

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFSib.K1sTableOfOwnRecords

variable (m : APFBuilder.OccupantRebuilt.Made) (eps : NNReal) (C : ℕ → NNReal) (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g)

open APFBuilder.OccupantRebuilt APFSib.K1Experiments

open APFAuditor.Fixed279

noncomputable def rev {g : ℕ} (T : Finset (Rd g)) : WordFrom Fr g :=
  ⟨g, testWord [fromSeat (fun _ => false)] T⟩

def menu (g : ℕ) : Set (WordFrom Fr g) :=
  {w | w = (whole g).val ∨ ∃ T, w = rev T}

abbrev P (g : ℕ) := {w // w ∈ menu g}

abbrev K (g : ℕ) := keptByProtocol (Record := Rec) menu keptFrag g

def old {g : ℕ} (p : P g) : Pr g := ⟨p.val,trivial⟩

noncomputable def base (g : ℕ) : P g := ⟨(whole g).val,.inl rfl⟩

noncomputable def rot {g : ℕ} (T : Finset (Rd g)) : P g := ⟨rev T,.inr ⟨T,rfl⟩⟩

def A (g : ℕ) (p : P g) := sufficientM m eps C hC g (old p)

def V (g : ℕ) (p : P g) := usesM m eps C hC g (old p)

def J (g : ℕ) := extensionalJoint (K g) (A m eps C hC g) (V m eps C hC g)

abbrev exactPart {g : ℕ} := DrawsExactly (K g) (A m eps C hC g) (V m eps C hC g) (fun _ => True)

end APFAuditor.List280
