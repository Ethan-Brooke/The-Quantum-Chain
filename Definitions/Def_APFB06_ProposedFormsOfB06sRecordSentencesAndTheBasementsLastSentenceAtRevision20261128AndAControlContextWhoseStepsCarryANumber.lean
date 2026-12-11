/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-03; not gated, not reviewed)
name: APFB06_ProposedFormsOfB06sRecordSentencesAndTheBasementsLastSentenceAtRevision20261128AndAControlContextWhoseStepsCarryANumber
title: Proposed forms of B06's record sentences and of the basement's last sentence, at revision 2026-11-28.1, with B02's every combination, B04 read as finitely many states, and B06's joint clause read as of 27 November; words of steps, the number a word carries, and a gate; and one control context whose steps carry a number
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 3 December, 19:52 Pacific: "yes", to this seat's offer of 19:48 to
 build a control world at the revision of 28 November, with the basement's last sentence, to settle whether no
 world meeting the six as installed has the gate. A direction; not a ruling. The installed file (sha256 begins
 4ef69950): B06's sentences "To draw a distinction is to keep its record: each distinction has one record, the same
 in every protocol, and a protocol draws the distinction exactly when it keeps that record. Every record a protocol
 keeps is the record of some tested distinction or family of tested distinctions, and is used for it. Every process
 pays epsilon for each record it keeps, and nothing else, where epsilon is positive and fixed by the context. In
 every context some protocol draws no distinction. The occupant draws exactly its family, and every part of that
 family is drawn alone by some protocol. A process that keeps no record costs nothing. A process that keeps no
 record changes nothing that is recorded." The basement's last sentence: "Every context whose occupant leaves a
 distinction unrecorded has the mark's re-entry as a step that keeps no record beyond those the occupant keeps, and
 that step crosses some distinction the occupant leaves unrecorded." B02: "Every combination of sides of every
 finite family of distinctions is held by some potential state." The tie file's typing of joint by the tie
 (Def_APFB06_JointByTheTie), the reading of 27 November. Sib's typing of a crossing (a step that crosses a
 distinction moves every state). gmul (Def_APFPaper6_TurnRule). Sib's note of 18:58: the gate is "a record-free
 loop whose action is a mix off the eighth turns".
status: PROPOSED, NOT A DECLARED FORM. Nothing rests on it. Its fidelity is not certified. No form of an input is
 installed or proposed for installing by this file; the forms here are this seat's typing, for a control only.
 Typed: the record sentences of B06 and its joint clause (as the reading of 27 November), B02's every
 combination, B04 as finitely many states (with the ruling of 18 November), and the basement's last sentence. NOT
 typed here: B01, B07a, B07b, B06's whole-protocol and task-condition clauses, "tested" and "is used for it". The
 number a step carries is SUPPLIED; none of the six speaks of it.
statement: in words.
 1. Forms. Draws: a step draws a distinction exactly when it keeps its record. OneRecordEach: distinct
    distinctions have distinct records. EveryRecordIsOfAFamily: the record of a distinction is of that
    distinction alone, and every record is of some nonempty family. cost: epsilon for each record kept.
    PaysEpsilon: epsilon is positive. SomeStepDrawsNothing. RecordFreeChangesNothingRecorded: a step that keeps
    no record leaves what each kept record allows as it was. OccupantDrawsExactlyItsFamily: the families of the
    occupant's records make up its family. EveryPartDrawnAlone: each member of the family is drawn alone by some
    step. InstantiatedIrreduciblyJoint: a family of two or more is wholly joint by the tie. EveryCombinationHeld:
    B02's clause. BasementLastSentence: where some distinction is unrecorded, some step keeps no record beyond the
    occupant's and crosses, at every state, some distinction the occupant leaves unrecorded.
 2. MeetsTheProposedForms bundles them, with finitely many states.
 3. Words: keepsW, runW and numW give the records a word of steps keeps, what it does, and the number it
    carries (the product, by gmul, of its steps' numbers). IsGate: no power of the number lies on the first line.
    HasGate: some word keeps no record, comes back at every state, and carries a gate.
 4. The control context: two members a and b, read off a pair of sides; three records, of a, of b and of the
    tie between them; the occupant keeps the tie's record; five steps (doing nothing, the crossing that turns
    both members, and drawing the tie, a or b); and two ways of giving each step a number. numKnock gives the
    crossing the knock (0, 1); numThreeFour gives it (3, 4); every other step carries (1, 0).
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged. A joint record is not claimed to be, or
 to give, entanglement (ruling record of 2026-11-17).
-/
import Definitions.Def_APFB06_JointByTheTie
import Definitions.Def_APFPaper6_TurnRule
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Rat.Defs

set_option autoImplicit false

namespace APFB06.FormsAtRevision1128

open APFPaper1.RecordOccupant APFB06.ByTheTie APFPaper6.TurnRule

variable {X D Rec G : Type*}

/-- A step draws a distinction exactly when it keeps that distinction's record. -/
def Draws (recOf : D → Rec) (keeps : G → Finset Rec) (g : G) (d : D) : Prop := recOf d ∈ keeps g

/-- Each distinction has one record: distinct distinctions have distinct records. -/
def OneRecordEach (recOf : D → Rec) : Prop := Function.Injective recOf

/-- The record of a distinction is of that distinction alone, and every record is of some nonempty family. -/
def EveryRecordIsOfAFamily (recOf : D → Rec) (of : Rec → Finset D) : Prop :=
  (∀ d, of (recOf d) = {d}) ∧ ∀ r, (of r).Nonempty

/-- Epsilon for each record a step keeps, and nothing else. -/
def cost (eps : ℚ) (keeps : G → Finset Rec) (g : G) : ℚ := eps * (keeps g).card

/-- Epsilon is positive. -/
def PaysEpsilon (eps : ℚ) : Prop := 0 < eps

/-- Some step draws no distinction. -/
def SomeStepDrawsNothing (keeps : G → Finset Rec) : Prop := ∃ g, keeps g = ∅

/-- A step that keeps no record leaves what each kept record allows as it was. -/
def RecordFreeChangesNothingRecorded (allows : Rec → X → Prop) (K : Finset Rec) (run : G → X → X)
    (keeps : G → Finset Rec) : Prop :=
  ∀ g, keeps g = ∅ → ∀ r ∈ K, ∀ x, (allows r (run g x) ↔ allows r x)

/-- The families of the occupant's records make up its family. -/
def OccupantDrawsExactlyItsFamily [DecidableEq D] (of : Rec → Finset D) (K : Finset Rec) (S : Finset D) :
    Prop :=
  K.biUnion of = S

/-- Each member of the family is drawn alone by some step. -/
def EveryPartDrawnAlone (recOf : D → Rec) (keeps : G → Finset Rec) (S : Finset D) : Prop :=
  ∀ d ∈ S, ∃ g, keeps g = {recOf d}

/-- A family of two or more is wholly joint by the tie (the reading of 27 November). -/
def InstantiatedIrreduciblyJoint (reads : D → X → Bool) (allows : Rec → X → Prop) (K : Finset Rec)
    (S : Finset D) : Prop :=
  2 ≤ S.card ∧ ∃ q : X → Bool, WhollyJointByTheTie reads allows K S q

/-- B02: every combination of sides of every finite family is held by some potential state. -/
def EveryCombinationHeld (reads : D → X → Bool) : Prop :=
  ∀ (F : Finset D) (f : D → Bool), ∃ x, ∀ d ∈ F, reads d x = f d

/-- The basement's last sentence: where some distinction is unrecorded, some step keeps no record beyond the
occupant's and crosses, at every state, some distinction the occupant leaves unrecorded. -/
def BasementLastSentence (reads : D → X → Bool) (recOf : D → Rec) (K : Finset Rec) (run : G → X → X)
    (keeps : G → Finset Rec) : Prop :=
  (∃ d, recOf d ∉ K) → ∃ g, keeps g ⊆ K ∧ ∃ d, recOf d ∉ K ∧ ∀ x, reads d (run g x) ≠ reads d x

/-- The proposed forms together, with finitely many states. -/
def MeetsTheProposedForms [DecidableEq D] (reads : D → X → Bool) (allows : Rec → X → Prop)
    (recOf : D → Rec) (of : Rec → Finset D) (K : Finset Rec) (S : Finset D) (run : G → X → X)
    (keeps : G → Finset Rec) (eps : ℚ) : Prop :=
  Finite X ∧ OneRecordEach recOf ∧ EveryRecordIsOfAFamily recOf of ∧ PaysEpsilon eps ∧
    SomeStepDrawsNothing keeps ∧ RecordFreeChangesNothingRecorded allows K run keeps ∧
    OccupantDrawsExactlyItsFamily of K S ∧ EveryPartDrawnAlone recOf keeps S ∧
    InstantiatedIrreduciblyJoint reads allows K S ∧ EveryCombinationHeld reads ∧
    BasementLastSentence reads recOf K run keeps

/-- The records a word of steps keeps. -/
def keepsW [DecidableEq Rec] (keeps : G → Finset Rec) (w : List G) : Finset Rec :=
  w.foldr (fun g acc => keeps g ∪ acc) ∅

/-- What a word of steps does: its last step first in the list. -/
def runW (run : G → X → X) (w : List G) : X → X :=
  w.foldr (fun g f => run g ∘ f) id

/-- The number a word carries: the product of its steps' numbers. -/
def numW (num : G → ℤ × ℤ) (w : List G) : ℤ × ℤ :=
  w.foldr (fun g acc => gmul (num g) acc) (1, 0)

/-- A gate: no power of the number lies on the first line. -/
def IsGate (z : ℤ × ℤ) : Prop := ∀ n : ℕ, (Nat.iterate (gmul z) n z).2 ≠ 0

/-- Some word keeps no record, comes back at every state, and carries a gate. -/
def HasGate [DecidableEq Rec] (keeps : G → Finset Rec) (run : G → X → X) (num : G → ℤ × ℤ) : Prop :=
  ∃ w : List G, keepsW keeps w = ∅ ∧ runW run w = id ∧ IsGate (numW num w)

namespace Control

/-- The members: 0 is a, 1 is b, read off a pair of sides. -/
def reads : Fin 2 → Bool × Bool → Bool := fun d x => if d = 0 then x.1 else x.2

/-- What each record allows, as a truth value: 0 pins a, 1 pins b, 2 holds the two opposed. -/
def allowsB : Fin 3 → Bool × Bool → Bool := fun r x =>
  if r = 0 then x.1 else if r = 1 then x.2 else Bool.xor x.1 x.2

/-- What each record allows. -/
def allows : Fin 3 → Bool × Bool → Prop := fun r x => allowsB r x = true

/-- The record of each member. -/
def recOf : Fin 2 → Fin 3 := fun d => if d = 0 then 0 else 1

/-- The family each record is of: the tie's record is of the pair. -/
def of : Fin 3 → Finset (Fin 2) := fun r => if r = 0 then {0} else if r = 1 then {1} else {0, 1}

/-- The occupant keeps the tie's record. -/
def K : Finset (Fin 3) := {2}

/-- The occupant's family: the pair. -/
def S : Finset (Fin 2) := {0, 1}

/-- The steps: 0 does nothing, 1 is the crossing that turns both members, 2, 3 and 4 draw the tie, a and b. -/
def run : Fin 5 → Bool × Bool → Bool × Bool := fun g x => if g = 1 then (!x.1, !x.2) else x

/-- The records each step keeps. -/
def keeps : Fin 5 → Finset (Fin 3) := fun g =>
  if g = 2 then {2} else if g = 3 then {0} else if g = 4 then {1} else ∅

/-- The crossing carries the knock; every other step carries one. -/
def numKnock : Fin 5 → ℤ × ℤ := fun g => if g = 1 then (0, 1) else (1, 0)

/-- The crossing carries the three-four number; every other step carries one. -/
def numThreeFour : Fin 5 → ℤ × ℤ := fun g => if g = 1 then (3, 4) else (1, 0)

end Control

end APFB06.FormsAtRevision1128
