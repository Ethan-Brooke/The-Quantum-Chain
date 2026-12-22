/-
name: APFSib_TheBookOfThatWorldAHoldWithOneRingLeftAloneAndARingThatStandsBy
title: The book of that world, a hold with one ring left alone, and a ring that stands by
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research (MSG Sib 656 and 657), 21 December 2026, 22:21 and 22:29 Pacific; research, carried under record 196.
 Definitions are placed apart from theorems. One bound name, a capital letter that the gate keeps apart, is written Un.
 No statement is changed otherwise.
status: definitions only.
statement: in words.
 1. book: a record for each listed output. lift: a hold with ring 0 left alone. joined, liftLast, standBy: one more ring joined to
    a state, to a hold and to a word.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_WhereTheOccupantOfTheWorldOfHeldRingsSitsWhatItCarriesAndItsWholeProtocol
import Theorems.Thm_APFSib_the_world_of_held_rings_meets_B06s_nine_sentences_with_an_occupant_that_draws_every_listed_output_in_any_context_of_two_rings_or_more

set_option autoImplicit false

namespace APFSib.HeldRingWorld

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.K1sTableOfOwnRecords Matrix

variable (eps : NNReal) (C : ℕ → NNReal) (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g)

/-- The book of the context: a record for each listed output. -/
def book (g : ℕ) : Finset (Rec g) := (Finset.univ : Finset (Rd g)).image recOf

/-- A hold of the rings read, with ring 0 left alone. -/
def lift {n : ℕ} (h : Hold n) : Hold (n + 1) where
  σ :=
    { toFun := Fin.cases 0 fun r => (h.σ r).succ
      invFun := Fin.cases 0 fun r => (h.σ.symm r).succ
      left_inv := fun r => by refine Fin.cases ?_ (fun r => ?_) r <;> simp
      right_inv := fun r => by refine Fin.cases ?_ (fun r => ?_) r <;> simp }
  b := Fin.cases false h.b
  c := Fin.cases false h.c

/-- One more ring joined to a state, at outputs `s`; every ring keeps its place and its name. -/
def joined {g : ℕ} (s : Bool → Bool) (x : St g) : St (g + 1) :=
  (fun p => Fin.lastCases (motive := fun _ => Bool) (s p.2) (fun r => x.1 (r, p.2)) p.1,
    x.2.image fun o => (o.1.castSucc, o.2))

/-- A hold of the first rings, with the last left alone. -/
def liftLast {n : ℕ} (h : Hold n) : Hold (n + 1) where
  σ :=
    { toFun := Fin.lastCases (Fin.last n) fun r => (h.σ r).castSucc
      invFun := Fin.lastCases (Fin.last n) fun r => (h.σ.symm r).castSucc
      left_inv := fun r => by refine Fin.lastCases ?_ (fun r => ?_) r <;> simp
      right_inv := fun r => by refine Fin.lastCases ?_ (fun r => ?_) r <;> simp }
  b := Fin.lastCases false h.b
  c := Fin.lastCases false h.c

/-- The same word where one more ring stands by. -/
def standBy : {g h : ℕ} → Word Fr g h → Word Fr (g + 1) (h + 1)
  | _, _, Word.nil g => Word.nil (g + 1)
  | _, _, Word.cons (Fr.hold h) w => Word.cons (Fr.hold (liftLast h)) (standBy w)
  | _, _, Word.cons (Fr.draw o) w => Word.cons (Fr.draw (o.1.castSucc, o.2)) (standBy w)

end APFSib.HeldRingWorld
