/-
name: APFSib_ManyReadingsHeldSideBySideOnRingsOfTheirOwnAndTheOneRunThatDoesThemAll
title: Many readings held side by side on rings of their own, and the one run that does them all
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet 00d4eba26, 22 December 2026, on the author's words to her of 10:03, "Yes", and 10:13, "Do we want to fix the one thing she may push on";
 research, not reviewed by the Auditor, carried under record 196.
status: definitions only.
statement: in words.
 1. beside, left, right: two readings in one context, each on rings of its own, and a hold of the one or of the other alone.
 2. rings, Members, start, allRuns, finish: the rings that k members take, the members, their preparations, their holds, and their ends, side by side.
 3. membersOf, oneBill, oneWhole: the members of a merged experiment, the bill of its one run, and the whole bill of the context it runs in.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_AQuestionsOwnReferenceWhatIsPaidAndReturnedAgainstItAndItsEffect
import Theorems.Thm_APFSib_K2_on_the_rebuilt_occupant_with_each_question_carrying_its_own_fixed_reference_so_what_is_returned_is_of_the_merged_classes

set_option autoImplicit false

namespace APFSib.K2OneRun

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose

variable {n : ℕ}

/-- Two readings held in one context, each on its own rings. -/
def beside {a b : ℕ} (p : Outs a) (q : Outs b) : Outs (a + b) :=
  fun x => Fin.addCases (motive := fun _ => Bool) (fun i => p (i, x.2)) (fun i => q (i, x.2)) x.1

/-- A hold of the first rings alone. -/
def left {a : ℕ} (b : ℕ) (h : Hold a) : Hold (a + b) :=
  ⟨finSumFinEquiv.symm.trans ((Equiv.sumCongr h.σ (Equiv.refl (Fin b))).trans finSumFinEquiv),
    Fin.addCases (motive := fun _ => Bool) h.b fun _ => false, Fin.addCases (motive := fun _ => Bool) h.c fun _ => false⟩

/-- A hold of the other rings alone. -/
def right (a : ℕ) {b : ℕ} (h : Hold b) : Hold (a + b) :=
  ⟨finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl (Fin a)) h.σ).trans finSumFinEquiv),
    Fin.addCases (motive := fun _ => Bool) (fun _ => false) h.b, Fin.addCases (motive := fun _ => Bool) (fun _ => false) h.c⟩

/-- The rings that `k` members take, `n` each. -/
def rings (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => n + rings n k

/-- Members: each a list of holds and the preparation it is run on. -/
abbrev Members (n : ℕ) := List (List (Hold n) × Outs n)

/-- All the preparations, held side by side. -/
def start : (L : Members n) → Outs (rings n L.length)
  | [] => fun x => x.1.elim0
  | b :: L => beside b.2 (start L)

/-- Each member's holds, done on its own rings. -/
def allRuns : (L : Members n) → List (Hold (rings n L.length))
  | [] => []
  | b :: L => b.1.map (left (rings n L.length)) ++ (allRuns L).map (right n)

/-- Every member's end, side by side. -/
def finish : (L : Members n) → Outs (rings n L.length)
  | [] => fun x => x.1.elim0
  | b :: L => beside (doneTo b.1 b.2) (finish L)

/-- The members of a completed merged experiment: each test, through each run, on each preparation. -/
def membersOf (T : Outs n → List (Hold n)) (E : List (Outs n)) (S : List (List (RMove n))) (P : List (Outs n)) : Members n :=
  E.flatMap fun o => S.flatMap fun w => P.map fun p => (holdsOf w ++ T o, p)

variable (m : Made) (e : NNReal) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g) (T : Outs n → List (Hold n))

/-- The bill of the one run of a completed merged experiment. -/
noncomputable def oneBill (e : NNReal) (T : Outs n → List (Hold n)) (E : List (Outs n)) (S : List (List (RMove n))) (P : List (Outs n)) : ℝ :=
  let L := membersOf T E S P
  calibration e (rings n L.length) (resource (rings n L.length) ⟨_, testWord (allRuns L) (marked (doneTo (allRuns L) (start L)))⟩)

/-- The whole bill of the context it runs in. -/
noncomputable def oneWhole (e : NNReal) (T : Outs n → List (Hold n)) (E : List (Outs n)) (S : List (List (RMove n))) (P : List (Outs n)) : ℝ :=
  let L := membersOf T E S P
  calibration e (rings n L.length) (resource (rings n L.length) (whole (rings n L.length)).val)

variable (hT : ∀ o, Tests (T o) o)

end APFSib.K2OneRun
