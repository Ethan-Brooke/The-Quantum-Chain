/-
name: APFBuilder_AFamilysScoreAsItsMembersOwnScoresAddedUpAndWhatTheEndsSayBuiltOnIt
title: A familys score as its members own scores added up and what the ends say built on it
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Results of Sib and the builder already on the tree, said again with a family scored by its members own scores added up (record 276, Auditor 316; after Sibs trial of 23 December and builder/673), 23 December 2026. No landed file is changed. Definitions are placed apart from theorems.
status: definitions only.
statement: in words.
 Defined here: membersBills, runScore, ToldAlike, Carrier, carried, rawScore, paidAt, shareAt, ownScore, returnedBy, paid, share, Question, Asked, Change, StrongEq, nullCont, IsLoop, returned. The score, the shares, the questions and the carrier, each as the tree has it, on the added up score.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_AFamilyOfReadingsReadThroughItsOrientedMultiplicityAndTheScoreOfTwoFamiliesMerged
import Definitions.Def_APFSib_ARunAsHoldsWhatRespectsMergingAndTheScoreOfAFamilyOfTestsRunsAndPreparations
import Definitions.Def_APFBuilder_TheRawStatesOfTheOccupantWithTheirFormsAndWhatAFamilyOfThemIsToTheCompletedScores
import Definitions.Def_APFSib_AQuestionsOwnReferenceWhatIsPaidAndReturnedAgainstItAndItsEffect
import Definitions.Def_APFSib_BranchesOfMergedRunsEventsOfBranchesKeptApartTheirMapsAndWhatTheyReturnInWholeBills
import Definitions.Def_APFSib_StatesAsFamiliesKeptApartTheShareOfWholeBillsAndQuestionsQuestionsAskedTogetherAndChangesSaidInBills
import Definitions.Def_APFSib_StrongEquivalenceOfFamiliesOfRunsFormalSumsOfRunsAndTheTwoNullSpaces
import Definitions.Def_APFSib_AFamilyWalkedBackOneFamilyAfterAnotherALoopAgainstItsReferenceAndTheTurnItMakes
import Definitions.Def_APFSib_TheEffectOfARunWhatIsReturnedTheStateOfAFamilyOfPreparationsAndItsDensity

set_option autoImplicit false

section

namespace APFBuilder.AddedUp

open APFSib.K1Experiments

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1FromTheTable

variable {n : ℕ}

/-- What the members of a family are paid, added up, each less half of what its whole reading costs: `eps` for each output that reads marked, less half of
`eps` for each output that is listed. -/
noncomputable def membersBills (eps : ℝ) (L : List (Outs n)) : ℝ := (L.map fun o => eps * ((marked o).card : ℝ) - eps * (2 * n) / 2).sum

variable (m : Made) (eps : NNReal) (C : ℕ → NNReal) (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g)

end APFBuilder.AddedUp

end

section

namespace APFBuilder.AddedUp

open APFSib.K2OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable Matrix

variable {n : ℕ}

variable (m : Made)

/-- **The completed score of a family of closed runs,** between a family of preparations and a family of tests: the ends
read as one family, by its members' own scores added up. No record is kept of which member read what. -/
noncomputable def runScore (eps : ℝ) (T : Outs n → List (Hold n)) (E : List (Outs n)) (S : List (List (RMove n)))
    (P : List (Outs n)) : ℝ := membersBills eps (endsOf T E S P)

variable (eps : NNReal) (C : ℕ → NNReal) (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g)

end APFBuilder.AddedUp

end

section

namespace APFBuilder.AddedUp

open APFBuilder.RawCarrier

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld APFBuilder.OccupantRebuilt

open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K1FromTheTable APFBuilder.K1Closed APFBuilder.StatesAsForms APFBuilder.AnyRule LawsOfForm Matrix

variable {n : ℕ}

/-- Two families are told alike when every completed score of them is alike: against every family of tests, after every family of runs. -/
def ToldAlike (e : ℝ) (T : Outs n → List (Hold n)) (P P' : List (Outs n)) : Prop :=
  ∀ (E : List (Outs n)) (S : List (List (RMove n))), runScore e T E S P = runScore e T E S P'

/-- **The carrier:** what a prepared family is to the completed scores, and nothing more. -/
def Carrier (e : ℝ) (T : Outs n → List (Hold n)) := Quot (ToldAlike e T)

/-- what a family puts on the carrier -/
def carried (e : ℝ) (T : Outs n → List (Hold n)) (P : List (Outs n)) : Carrier e T := Quot.mk _ P

variable (e : ℝ) (he : 0 < e) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

/-- K1's score of one raw state tested by another: the bill of the completed run, less half of the whole bill -/
noncomputable def rawScore (e : ℝ) (T : Outs n → List (Hold n)) (m : Made) (y x : Raw m n) : ℝ := runScore e T [rawReading m n y] [[]] [rawReading m n x]

end APFBuilder.AddedUp

end

section

namespace APFBuilder.AddedUp

open APFSib.K2FixedClose

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant

open scoped ComplexOrder

variable {n : ℕ}

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

/-- What a family of preparations pays to the question: the completed score of `S` drawn beside the `L` runs that do nothing. -/
noncomputable def paidAt (L : ℕ) (P : List (Outs n)) (S : List (List (RMove n))) : ℝ := runScore eps T P (reference n L ++ S) P

/-- **What the question returns:** what is paid, over what is paid when `S` too is `L` runs that do nothing. The number `L`
is the question's own. It is not read off the listing of `S`. -/
noncomputable def shareAt (L : ℕ) (P : List (Outs n)) (S : List (List (RMove n))) : ℝ :=
  paidAt eps T L P S / paidAt eps T L P (reference n L)

variable (m : Made) (e : NNReal) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)

end APFBuilder.AddedUp

end

section

namespace APFBuilder.AddedUp

open APFSib.K5OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant

open scoped TensorProduct ComplexOrder

variable {k n : ℕ}

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

/-- What a branch's ends pay, closed on themselves: the completed score of the ends with the branch run on `P`. -/
noncomputable def ownScore (S : Branch n) (P : List (Outs n)) : ℝ := runScore eps T (endsAfter S P) S P

/-- **What an event returns:** what its branches' ends pay, over what the `N` branches of `L` runs that do nothing pay. -/
noncomputable def returnedBy (N L : ℕ) (E : Event n) (P : List (Outs n)) : ℝ :=
  (E.map fun S => ownScore eps T S P).sum / (N * ownScore eps T (reference n L) P)

end APFBuilder.AddedUp

end

section

namespace APFBuilder.AddedUp

open APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder Kronecker

variable {m n : ℕ}

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

/-- What a branch's ends pay on families kept apart: family by family, added. -/
noncomputable def paid (S : Branch n) (F : List (List (Outs n))) : ℝ := (F.map fun P => ownScore eps T S P).sum

/-- **The share of whole bills.** What the event's branches pay, over what `N` branches of `L` runs that do nothing pay. -/
noncomputable def share (N L : ℕ) (E : Event n) (F : List (List (Outs n))) : ℝ :=
  (E.map fun S => paid eps T S F).sum / (N * paid eps T (reference n L) F)

/-- A question: an event that never returns more than was there. -/
structure Question where
  N : ℕ
  L : ℕ
  E : Event n
  hN : 1 ≤ N
  hL : 1 ≤ L
  most : ∀ F : Kept n, share eps T N L E F.1 ≤ 1

/-- Questions asked together: events that, together, return exactly what was there. -/
structure Asked where
  k : ℕ
  N : ℕ
  L : ℕ
  E : Fin k → Event n
  hN : 1 ≤ N
  hL : 1 ≤ L
  all : ∀ F : Kept n, ∑ o, share eps T N L (E o) F.1 = 1

/-- A change: an event that returns exactly what was there. -/
structure Change where
  N : ℕ
  L : ℕ
  E : Event n
  hN : 1 ≤ N
  hL : 1 ≤ L
  all : ∀ F : Kept n, share eps T N L E F.1 = 1

end APFBuilder.AddedUp

end

section

namespace APFBuilder.AddedUp

open APFSib.K2OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

variable {n : ℕ}

/-- **Strong closed-boundary readout equivalence** (Paper 5): the same completed scores after every closed prefix, before
every closed suffix, from every family of preparations to every family of tests. Where one is defined the other is, since
every closed run runs from every preparation (file 1, 1). -/
def StrongEq (eps : ℝ) (T : Outs n → List (Hold n)) (S S' : List (List (RMove n))) : Prop :=
  ∀ (V Un : List (List (RMove n))) (E P : List (Outs n)),
    runScore eps T E (through V S Un) P = runScore eps T E (through V S' Un) P

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ e, Tests (T e) e)

variable (m : Made)

/-- Paper 5's contextual null space: the real span of the differences of strongly equivalent families. -/
noncomputable def nullCont : Submodule ℝ (Formal n) :=
  Submodule.span ℝ {X | ∃ S S' : List (List (RMove n)), StrongEq eps T S S' ∧ X = fam S - fam S'}

end APFBuilder.AddedUp

end

section

namespace APFBuilder.AddedUp

open APFSib.K3OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun

variable {n : ℕ}

/-- **A loop against `L`:** the family and then its walk back, either way about, are one to every completed score with
`L * L` runs that do nothing. -/
def IsLoop (eps : ℝ) (T : Outs n → List (Hold n)) (L : ℕ) (S : List (List (RMove n))) : Prop :=
  1 ≤ L ∧ StrongEq eps T (then_ S (back S)) (reference n (L * L)) ∧ StrongEq eps T (then_ (back S) S) (reference n (L * L))

end APFBuilder.AddedUp

end

section

namespace APFBuilder.AddedUp

open APFSib.K2OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open scoped ComplexOrder

variable {n : ℕ}

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ e, Tests (T e) e)

/-- **What a family of preparations returns to a family of runs:** half, and half of what the completed experiment scores
when the runs come between, over what it scores when nothing does. -/
noncomputable def returned (P : List (Outs n)) (S : List (List (RMove n))) : ℝ :=
  1 / 2 + runScore eps T P S P / (2 * S.length * runScore eps T P [[]] P)

variable (m : Made) (e : NNReal) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)

end APFBuilder.AddedUp

end
