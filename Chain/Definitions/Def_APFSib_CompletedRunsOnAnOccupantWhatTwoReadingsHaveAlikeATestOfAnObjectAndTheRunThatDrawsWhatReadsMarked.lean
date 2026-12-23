/-
name: APFSib_CompletedRunsOnAnOccupantWhatTwoReadingsHaveAlikeATestOfAnObjectAndTheRunThatDrawsWhatReadsMarked
title: Completed runs on an occupant: what two readings have alike, a test of an object, and the run that draws what reads marked
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 22 December 2026, 08:50 Pacific (Closet b482ae941), on the author's word to Sib of 08:38 Pacific: "Yes - let's finish k1"; research,
 carried by the builder under record 196.
status: definitions only.
statement: in words.
 1. alike: on how many outputs two readings are alike. doneTo: what a list of holds does to a reading.
 2. Tests: holds that bring an object to where every listed output reads marked. toSeat, fromSeat: the one hold to the seat, and from it.
 3. marked: the outputs that read marked. after, testWord: the holds and then a word; the holds and then the drawing of a set.
 4. theScore: the score that the rebuilt occupant's own kept records give on the objects of its context.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFAuditor_on_the_rebuilt_occupants_own_whole_drawing_B06s_drawing_K1s_typed_form_its_table_and_its_additivity_hold_together_at_k_one_and_a_bill_of_two_n_epsilon
import Theorems.Thm_APFBuilder_the_rebuilt_occupant_is_one_of_the_occupants_on_which_K1_as_Paper_5_asks_it_holds_so_what_that_theorem_takes_is_met_together

set_option autoImplicit false

namespace APFSib.K1Experiments

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1FromTheTable

variable {n : ℕ}

/-- On how many outputs two readings are alike. -/
def alike (a b : Outs n) : ℕ := (Finset.univ.filter fun i : Fin n × Bool => a i = b i).card

/-- What a list of holds, done one after another, does to a reading. -/
def doneTo (l : List (Hold n)) (o : Outs n) : Outs n := l.foldl (fun o h => h.act o) o

/-- A test of `e`: holds that bring `e` to where every listed output reads marked, as at the occupant's seat. -/
def Tests (l : List (Hold n)) (e : Outs n) : Prop := doneTo l e = fun _ => true

def toSeat (e : Outs n) : Hold n :=
  ⟨1, fun r => xor (e (r, false)) (e (r, true)), fun r => !(e (r, true))⟩

def fromSeat (v : Outs n) : Hold n :=
  ⟨1, fun r => xor (v (r, false)) (v (r, true)), fun r => !(v (r, false))⟩

/-- The outputs that read marked. -/
def marked (z : Outs n) : Finset (Rd n) := Finset.univ.filter fun i => z i = true

/-- The holds of `l`, ring 0 left alone, and then the word `w`. -/
def after : List (Hold n) → Word Fr n n → Word Fr n n
  | [], w => w
  | h :: l, w => Word.cons (Fr.hold (lift h)) (after l w)

variable (m : Made)

variable (eps : NNReal) (C : ℕ → NNReal) (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g)

/-- The word of a completed test: the holds, and then the drawing of `S`. -/
noncomputable def testWord (l : List (Hold n)) (S : Finset (Rd n)) : Word Fr n n := after l (drawAll S.toList)

/-- The score that the occupant's own kept records give, on the objects of its context (row 4052). -/
noncomputable abbrev theScore : APFB01.PhysicalState (CtM m eps C n) → APFB01.PhysicalState (CtM m eps C n) → ℝ :=
  completedScore (fun (t : TkM m eps C hC n) q => t.1 q) (tkM m eps C hC n) (fun _ => false) (kept n)
    (sufficientM m eps C hC n) (usesM m eps C hC n) (keptByFragments (Rec := Rec) keptFrag n (whole n).val.2) (eps : ℝ)

end APFSib.K1Experiments
