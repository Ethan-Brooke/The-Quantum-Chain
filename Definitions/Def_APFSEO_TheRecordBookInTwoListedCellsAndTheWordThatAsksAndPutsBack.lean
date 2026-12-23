/-
name: APFSEO_TheRecordBookInTwoListedCellsAndTheWordThatAsksAndPutsBack
title: The record book in two listed cells and the word that asks and puts back
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What the rotating reference lets us ask" (Closet apf-seo/mobius-admission-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: bits, book, encodes, withBook, Question, localTest, ask, reconstruct, restore, repaired, withCheck. No cell is added to the original memory.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_AWordOfHoldsAndDrawsWrittenAsOriginalWiresAndReadings
import Theorems.Thm_APFSEO_For_each_starting_book_every_word_of_the_rebuilt_pair_becomes_one_original_word_that_runs_exactly_when_it_runs_at_each_worlds_own_full_capacity

set_option autoImplicit false

set_option linter.unnecessarySeqFocus false

namespace WireCheck

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1FromTheTable APFSib.K1Experiments

open RingExperiment RawRotation

open APFMark.Inside LawsOfForm

/-- The two listed cells encode the live record set. Neither belongs to the
    eighteen ring interior cells. -/
def bits (a b : Bool) : Book :=
  Finset.univ.filter fun p : Rd 1 => (if p.2 then b else a) = true

def book (z : Mem) : Book := bits (value (z.1 0)) (value (z.1 1))

def encodes (z : Mem) (o : PairState) (B : Book) := tracks z o ∧ book z = B

def withBook (z : Mem) (B : Book) : Mem :=
  (fun i => normal (decide ((0,decide (i = 1)) ∈ B)),z.2)

abbrev Question := Book → PairState → Bool

def localTest (P : Question) := branch (.var 0) fun a => branch (.var 1) fun b =>
  test (P (bits a b))

/-- Save listed cell 0 in the first drive while asking the question. -/
def ask (P : Question) : Wire2 :=
  (fun i => if i = 0 then localTest P else .var i.val,
   fun j => if j = 0 then .var 0 else .var (2+j.val))

def reconstruct (o : PairState) := decide (o (0,false) = o (0,true))

/-- Restore the first drive from outputs 3 and 7. Undo the coming permutation
    on the record cells. The new values need only agree at the Boolean level. -/
def restore (σ : Equiv.Perm (Fin 2)) : Wire2 :=
  (fun i => if σ.symm i = 0 then .var 2 else .var 1,
   fun j => if j = 0 then test reconstruct else .var (2+j.val))

def repaired (P : Question) (σ : Equiv.Perm (Fin 2)) (z : Mem) :=
  runWire G.dims (restore σ) (runWire G.dims (ask P) z)

def withCheck (P : Question) (σ : Equiv.Perm (Fin 2)) (w : W) : W :=
  .cons (.wire G (ask P)) (.cons (.read G 0) (.cons (.wire G (restore σ)) w))

end WireCheck
