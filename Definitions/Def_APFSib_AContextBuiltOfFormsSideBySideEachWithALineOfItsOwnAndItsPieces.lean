/-
name: APFSib_AContextBuiltOfFormsSideBySideEachWithALineOfItsOwnAndItsPieces
title: A context built of forms side by side each with a line of its own and its pieces
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: Forms, OwnLines, every_line, Hold', Brings, Piece, (an instance), (an instance), readOn, OfARing. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_AContextGivenByAListOfMarksAndACommonKnockThatGoesWithEveryHoldAndWhenItIsWhole
import Theorems.Thm_APFSib_If_a_common_knock_goes_with_every_hold_and_feeds_one_place_from_another_and_the_context_is_whole_then_its_marks_fall_in_rings_and_the_ends_hold_on_it

set_option autoImplicit false

namespace APFSib.FromForms

open APFSib.RingsFromTheKnock APFSib.EveryContext APFSib.NoRecord APFSib.FromMarks APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld APFOccupant.RingWords

open APFOccupant.RingWordsSpread Matrix APFSib.K1Experiments APFSib.K2Readout

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike

variable {S J : Type} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]

/-- **A context built of forms:** whose each mark is, and the run that crosses each form's line. It may have any other steps besides. -/
structure Forms (S J : Type) extends Marks S where
  of : S → J
  cross : J → List toMarks.Step

variable (C : Forms S J)

/-- what is said of the crossings -/
structure OwnLines : Prop where
  /-- a crossing neither joins nor parts families that read alike -/
  hold : ∀ j, HoldM C.toMarks (C.run (C.cross j))
  /-- it leaves the other forms as they were -/
  apart : ∀ j x p, C.of p ≠ j → C.reads (C.run (C.cross j) x) p = C.reads x p
  /-- made again and again, it runs through every combination of its own form's marks -/
  through : ∀ j x (o : S → Bool), ∃ i : ℕ, ∀ p, C.of p = j → C.reads ((C.run (C.cross j))^[i] x) p = o p

variable {C}

variable (C) in
/-- every line crossed, one after another -/
noncomputable def every_line : List C.Step := (Finset.univ.toList.map C.cross).flatten

variable (C) in
/-- **A hold of the context,** the common knock included: it neither joins nor parts families that read alike, and it goes with every line crossed at once -/
structure Hold' (v : List C.Step) : Prop where
  neither : HoldM C.toMarks (C.run v)
  goes : ∀ x y, C.reads y = C.reads (C.run (every_line C) x) → C.reads (C.run v y) = C.reads (C.run (every_line C) (C.run v x))

variable (C) in
/-- what a hold brings from one mark's place to another's, turned over or not -/
def Brings (p q : S) : Prop := ∃ v, Hold' C v ∧ ∃ s, ∀ x, C.reads (C.run v x) q = xor (C.reads x p) s

/-- the marks that some hold brings `p`'s reading to -/
abbrev Piece (C : Forms S J) (p : S) := {q : S // Brings C p q}

noncomputable instance (p : S) : Fintype (Piece C p) := Fintype.ofFinite _

noncomputable instance (p : S) : DecidableEq (Piece C p) := Classical.decEq _

variable (C) in
open Classical in
/-- the same context, read only on one piece. Its states and its steps are the whole context's. -/
noncomputable def readOn (p : S) : Marks (Piece C p) where
  X := C.X
  reads x q := C.reads x q.1
  every o := by
    obtain ⟨x, hx⟩ := C.every fun q => if h : Brings C p q then o ⟨q, h⟩ else false
    exact ⟨x, funext fun q => (congrFun hx q.1).trans (dif_pos q.2)⟩
  Step := C.Step
  does := C.does

/-- `p` is a mark of a ring: its form's crossing made twice turns it over -/
def OfARing (C : Forms S J) (p : S) : Prop := ∀ x, C.reads (C.run (C.cross (C.of p)) (C.run (C.cross (C.of p)) x)) p = !(C.reads x p)

end APFSib.FromForms
