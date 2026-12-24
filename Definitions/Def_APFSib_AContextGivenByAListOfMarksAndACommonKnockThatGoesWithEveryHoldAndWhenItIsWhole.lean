/-
name: APFSib_AContextGivenByAListOfMarksAndACommonKnockThatGoesWithEveryHoldAndWhenItIsWhole
title: A context given by a list of marks and a common knock that goes with every hold and when it is whole
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: net', KeepsNets', allOn', offAt', Marks, Marks.run, AlikeM, HoldM, both, CommonKnock, Whole, paired, part, Says193, asMarks, bareMark. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_WhatStaysThroughEveryHoldAndAContextWhoseListLeavesNothingOut
import Definitions.Def_APFSib_AWayRoundTheOutputsOfAListThatNoHoldChangesAndAListThatIsOnePiece
import Theorems.Thm_APFSib_A_hold_leaves_no_record_anywhere_exactly_when_holds_can_put_the_whole_state_back_and_in_what_the_context_lists_every_hold_can_be_undone
import Theorems.Thm_APFSib_A_list_of_outputs_with_a_common_knock_is_held_rings_exactly_when_it_is_one_piece_and_there_is_one_way_round_its_outputs_that_no_hold_changes

set_option autoImplicit false

namespace APFSib.FromMarks

open APFSib.RingsFromTheKnock APFSib.EveryContext APFSib.NoRecord APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld APFOccupant.RingWords APFOccupant.RingWordsSpread Matrix

open APFSib.K1Experiments APFSib.K2Readout

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike

variable {S : Type} [Fintype S] [DecidableEq S]

/-- What a family leaves at one place of the list, once each mark beside its reverse is gone. -/
def net' (L : List (S → Bool)) (i : S) : ℤ := (L.map fun o => sgn (o i)).sum

def KeepsNets' (f : (S → Bool) → (S → Bool)) : Prop :=
  ∀ P P' : List (S → Bool), (∀ i, net' P i = net' P' i) → ∀ i, net' (P.map f) i = net' (P'.map f) i

def allOn' : S → Bool := fun _ => true

def offAt' (p : S) : S → Bool := fun i => decide (i ≠ p)

/-- **A context of marks:** states, a list of marks that is read, every reading met, and steps. The states may take in everything that is present. -/
structure Marks (S : Type) where
  X : Type
  reads : X → S → Bool
  every : ∀ o, ∃ x, reads x = o
  Step : Type
  does : Step → X → X

variable (C : Marks S)

def Marks.run (u : List C.Step) (x : C.X) : C.X := u.foldl (fun y s => C.does s y) x

/-- two families read alike: at every place they leave the same -/
def AlikeM (P P' : List C.X) : Prop := ∀ i, net' (P.map C.reads) i = net' (P'.map C.reads) i

/-- **A hold:** it neither joins nor parts families that read alike. The knock is not mentioned. -/
def HoldM (f : C.X → C.X) : Prop := ∀ P P' : List C.X, AlikeM C P P' ↔ AlikeM C (P.map f) (P'.map f)

/-- what two readings come to by a table, marks counted one way and no marks the other -/
noncomputable def both (A : S → S → ℝ) (o o' : S → Bool) : ℝ := ∑ p, ∑ q, A p q * sg (o p) * sg (o' q)

/-- **(a) The common knock.** A run of the context's own that is a hold, that goes with every hold, and that at some one place takes what another place had. -/
structure CommonKnock (k : List C.Step) : Prop where
  hold : HoldM C (C.run k)
  common : ∀ v, HoldM C (C.run v) → ∀ x, C.reads (C.run k (C.run v x)) = C.reads (C.run v (C.run k x))
  across : ∃ p q : S, q ≠ p ∧ ∃ s, ∀ x, C.reads (C.run k x) p = xor (C.reads x q) s

/-- **(b) The context is whole.** -/
structure Whole : Prop where
  /-- one piece: what every hold leaves as it is, between two marks read alike both ways, is only a number -/
  onePiece : ∀ A : S → S → ℝ, (∀ p q, A p q = A q p) → (∀ v, HoldM C (C.run v) → ∀ x y, both A (C.reads (C.run v x)) (C.reads (C.run v y)) = both A (C.reads x) (C.reads y)) →
    OnlyANumber A
  /-- any reading can be taken to any other -/
  reached : ∀ x y : C.X, ∃ v, HoldM C (C.run v) ∧ C.reads (C.run v x) = C.reads y
  /-- nothing is left out: what brings the list back brings everything back -/
  nothingLeftOut : ∀ v, HoldM C (C.run v) → ∀ x, C.reads (C.run v x) = C.reads x → C.run v x = x

/-- the same context with its list read in pairs -/
def paired {n : ℕ} (e : S ≃ Fin n × Bool) : Context n where
  X := C.X
  reads x := C.reads x ∘ e.symm
  every o := by obtain ⟨x, hx⟩ := C.every (o ∘ e); exact ⟨x, by rw [hx]; funext i; simp⟩
  Step := C.Step
  does := C.does

variable {C}

/-- a ring's number from its two marks -/
noncomputable def part (b : Bool) : ℂ := if b then (1 + Complex.I) / 2 else (1 - Complex.I) / 2

/-- what record 193 says of a hold, clause by clause, as in `NoRecord` -/
def Says193 {n : ℕ} (F : Context n) (u : List F.Step) : Prop :=
  (∃ H : Hold n, ∀ x, F.reads (F.run u x) = H.act (F.reads x)) ∧
  (∀ x y, F.reads y = cknock (F.reads x) → F.reads (F.run u y) = cknock (F.reads (F.run u x))) ∧
  (∀ x y, TheMoverDrawn.alike (F.reads (F.run u x)) (F.reads (F.run u y)) = TheMoverDrawn.alike (F.reads x) (F.reads y)) ∧
  (KeepsNoRecordAnywhere F u ∧ ∀ (q : F.X → Prop) (v : List F.Step), IsHold F (F.run v) → ∀ x, F.reads (F.run u x) = F.reads (F.run v x) → (q (F.run u x) ↔ q (F.run v x))) ∧
  (∃ v, IsHold F (F.run v) ∧ ∀ x, F.run v (F.run u x) = x) ∧
  (IsHold F (F.run []) ∧ ∀ x, F.run u x = F.run u (F.run [] x))

/-- a context of rings, with nothing said of its rings -/
def asMarks {n : ℕ} (F : Context n) : Marks (Fin n × Bool) where
  X := F.X
  reads := F.reads
  every := F.every
  Step := F.Step
  does := F.does

/-- one mark, turned over by its one step -/
def bareMark : Marks Unit where
  X := Unit → Bool
  reads := id
  every o := ⟨o, rfl⟩
  Step := Unit
  does _ o := fun i => !o i

end APFSib.FromMarks
