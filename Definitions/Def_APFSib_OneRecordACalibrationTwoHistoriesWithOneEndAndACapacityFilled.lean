/-
APF Foundation Ledger — definition node DRAFT (Sib, 2026-12-18; not gated, not reviewed)
name: APFSib_OneRecordACalibrationTwoHistoriesWithOneEndAndACapacityFilled
title: One unit a record as a calibration; two histories with one end; and a filled capacity
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-18 08:04: "Does the seekers result represent a derivation of closed world
 completeness?"; 08:06: "You run it", of the test: inside the trial's 3ε budget, can any record, order-sensitive
 ones included, tell the two histories apart? Seeker 270 (Closet d10f8de): two histories from one source, the
 home make before the service and after it, end in the same room with the same three kept addresses and the same
 3ε (sameTotals); a word whose charge is the three keys bills 3ε, and one more fresh key adds at least ε
 (afterThree). The B06 continuation class of record is APFPaper1.Continuation.Cont: a word executes and its
 calibrated whole resource is at most the capacity of the context it starts in.
status: SUPPLIED definitions, this seat's, in the master's general setting of words (APFPaper1.Continuation).
 Nothing is derived from the inputs.
statement: in words.
 1. cardCal: the calibration that counts records, one unit each, as the one world's does.
 2. SameEnd a b x: two words from x reach exactly the same states.
 3. Full s c: a set of records whose count is the capacity c.
 4. A toy world for a witness, one context and four states: from the start, step A goes to state 1 and step B to
    state 2, each keeping records 0 and 1; the merge takes state 1 or 2 to state 3, keeping record 2; the note,
    at state 1 only, keeps record 3 and stays. toyWord lists a word's steps; toyResource is what it keeps.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper1_ContinuationWords
import Mathlib.Data.Finset.Card

set_option autoImplicit false

namespace APFSib.CompletenessAtCapacity

open APFPaper1.Continuation

/-- 1. One unit a record. -/
def cardCal {Context : Type} {Rec : Context → Type} (g : Context) (s : Finset (Rec g)) : NNReal :=
  ((s.card : ℕ) : NNReal)

/-- 2. Two words from `x` reach exactly the same states. -/
def SameEnd {Context : Type} {Frag : Context → Context → Type} {Raw : Context → Type}
    (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop) {g h : Context}
    (a b : Word Frag g h) (x : Raw g) : Prop :=
  ∀ y : Raw h, Executes step a x y ↔ Executes step b x y

/-- 3. A set of records whose count is the capacity. -/
def Full {Context : Type} {Rec : Context → Type} (g : Context) (s : Finset (Rec g)) (c : NNReal) : Prop :=
  cardCal g s = c

/-- 4. A toy world: the step relation, what each step keeps, what a word keeps, and a word by its list. -/
def toyStep (_ _ : Unit) (f : Fin 4) (x y : Fin 4) : Prop :=
  (f = 0 ∧ x = 0 ∧ y = 1) ∨ (f = 1 ∧ x = 0 ∧ y = 2) ∨ (f = 2 ∧ (x = 1 ∨ x = 2) ∧ y = 3) ∨
    (f = 3 ∧ x = 1 ∧ y = 1)

def toyKeep (f : Fin 4) : Finset (Fin 4) := if f = 2 then {2} else if f = 3 then {3} else {0, 1}

def toyRes : {g h : Unit} → Word (fun (_ _ : Unit) => Fin 4) g h → Finset (Fin 4)
  | _, _, Word.nil _ => ∅
  | _, _, Word.cons f w => toyKeep f ∪ toyRes w

def toyResource (g : Unit) (w : WordFrom (fun (_ _ : Unit) => Fin 4) g) : Finset (Fin 4) := toyRes w.2

def toyWord (l : List (Fin 4)) : Word (fun (_ _ : Unit) => Fin 4) () () :=
  l.foldr (fun f w => Word.cons f w) (Word.nil ())

end APFSib.CompletenessAtCapacity
