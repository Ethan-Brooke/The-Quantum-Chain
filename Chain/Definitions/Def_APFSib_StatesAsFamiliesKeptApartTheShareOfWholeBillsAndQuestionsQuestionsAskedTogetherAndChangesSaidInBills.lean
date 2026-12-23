/-
name: APFSib_StatesAsFamiliesKeptApartTheShareOfWholeBillsAndQuestionsQuestionsAskedTogetherAndChangesSaidInBills
title: States as families kept apart, the share of whole bills, and questions, questions asked together and changes, said in bills
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the closing theorem on the rebuilt occupant, Closet d8a13b846, 22 December 2026, on the author's word to him of 15:37, "It's discharged what's next";
 research, carried under record 196. Definitions are placed apart from theorems, in layers. No statement is changed.
status: definitions only.
statement: in words.
 No matrix enters Kept, paid, share, Question, Asked, Change or endsKept.
 1. Kept: families of preparations kept apart, a record saying which. paid, share: what an event's branches pay on it, over what runs that do nothing pay.
 2. Question: an event whose share is at most one on every state. Asked: events whose shares sum to one. Change: an event whose share is one.
 3. outerOf, rho: a state's matrix. alone: one family by itself. endsKept: the ends, with the event's record kept as well.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFTarget_TwoReadingsOfSaturationTheClosureReadingAndTheGaussianRationalReadingAndTheStrongTargetHeldToTheClosureReading
import Definitions.Def_APFTarget_TheFarEndsComplexSoundFormTheReadoutAlgebraRepresentedFaithfullyWithEveryEffectInItsImageAndItsImageClosedUnderMultiplicationByI
import Definitions.Def_APFSib_OneEventAfterAnother
import Theorems.Thm_APFSib_K5_on_the_rebuilt_occupant_its_four_clauses_together_for_every_event_of_the_fragment_on_a_member_beside_a_reference_of_the_occupants_own_rings

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder Kronecker

variable {m n : ℕ}

/-- Families of preparations kept apart, a record saying which, not all of them coming to nothing. -/
abbrev Kept (n : ℕ) : Type := {F : List (List (Outs n)) // ∃ P ∈ F, famNum P ≠ 0}

/-- The families' own squares, summed. -/
noncomputable def outerOf (F : List (List (Outs n))) : Matrix (Fin n) (Fin n) ℂ := (F.map fun P => vecMulVec (famNum P) (star (famNum P))).sum

/-- The matrix of a state. -/
noncomputable def rho (F : List (List (Outs n))) : Matrix (Fin n) (Fin n) ℂ := (((outerOf F).trace.re : ℝ) : ℂ)⁻¹ • outerOf F

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

/-- What a branch's ends pay on families kept apart: family by family, added. -/
noncomputable def paid (S : Branch n) (F : List (List (Outs n))) : ℝ := (F.map fun P => ownScore eps T S P).sum

/-- **The share of whole bills.** What the event's branches pay, over what `N` branches of `L` runs that do nothing pay. -/
noncomputable def share (N L : ℕ) (E : Event n) (F : List (List (Outs n))) : ℝ :=
  (E.map fun S => paid eps T S F).sum / (N * paid eps T (reference n L) F)

/-- One family is kept. -/
def alone (P : Prep n) : Kept n := ⟨[P.1], P.1, List.mem_singleton.2 rfl, P.2⟩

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

/-- The ends of families kept apart, the event's record kept as well. -/
def endsKept (E : Event n) (F : List (List (Outs n))) : List (List (Outs n)) := F.flatMap fun P => E.map fun S => endsAfter S P

end APFSib.ClosingOnTheOccupant
