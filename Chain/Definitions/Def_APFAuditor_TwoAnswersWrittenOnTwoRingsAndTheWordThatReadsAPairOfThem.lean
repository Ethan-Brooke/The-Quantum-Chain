/-
name: APFAuditor_TwoAnswersWrittenOnTwoRingsAndTheWordThatReadsAPairOfThem
title: Two answers written on two rings, and the word that reads a pair of them
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 296, on Sib 665 and builder 631 and 632, Closet 80f74fdf8, auditor/296/check294, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems. No statement is changed.
status: definitions only.
statement: in words.
 keyA, keyB, marks: the output that each answer draws. first, cut: the states after one writing and after two. selectPair, readTwo, writeRead, out, undoes: the hold that leaves only a chosen pair true, and
 the words that read it. completed: these with the whole drawing after.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_TheRebuiltOccupantItsListItsTasksItsRecordsItsSeatAndWhatItCarries
import Theorems.Thm_APFBuilder_the_rebuilt_occupant_meets_B06s_nine_sentences_holds_every_distinction_of_its_context_and_has_K1s_typed_form_on_its_own_records_at_a_whole_bill_of_two_n_k_epsilon

set_option autoImplicit false

namespace APFAuditor.Register296

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt

variable (m : Made) (e : NNReal) (C : ℕ → NNReal) (cap : ∀ g, e * (2 * g : ℕ) ≤ C g)

abbrev keyA (a : Bool) : Rd 2 := (0,a)

abbrev keyB (b : Bool) : Rd 2 := (1,b)

def marks (a b : Bool) : Finset (Rd 2) := {keyB b,keyA a}

noncomputable def first (a : Bool) : StM m 2 := ((seatM m 2).1,{keyA a})

noncomputable def cut (a b : Bool) : StM m 2 := ((seatM m 2).1,marks a b)

/-- Two already available slots. Their marked outputs, not their names, guard a hold.
From all true, it leaves precisely the two queried readings true. -/
def selectPair (a b : Bool) : Hold 3 :=
  APFSib.HeldRingWorld.lift (⟨Equiv.refl _,fun _ => true,fun i => if i = 0 then a else b⟩ : Hold 2)

def readTwo (a b : Bool) (back : Hold 3) {g : ℕ} (tail : Word Fr 2 g) : Word Fr 2 g :=
  .cons (.hold (selectPair a b)) (.cons (.draw (keyA a)) (.cons (.draw (keyB b)) (.cons (.hold back) tail)))

def writeRead (a b : Bool) (back : Hold 3) {g : ℕ} (tail : Word Fr 2 g) : Word Fr 2 g :=
  .cons (.draw (keyA a)) (.cons (.draw (keyB b)) (readTwo a b back tail))

def undoes (a b : Bool) (back : Hold 3) : Prop :=
  ∀ x, back.act ((selectPair a b).act x) = x

noncomputable def out (a b : Bool) (back : Hold 3) : StM m 2 :=
  (m.act 2 back (m.act 2 (selectPair a b) (seatM m 2).1),marks a b)

noncomputable def completed (a b : Bool) (back : Hold 3) :=
  writeRead a b back (drawAll (Finset.univ : Finset (Rd 2)).toList)

end APFAuditor.Register296
