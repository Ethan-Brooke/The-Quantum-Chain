/-
name: APFBuilder_TheMarksOfThePageOneByOneAndWhatItIsToBeARecordAndToTellTheTruth
title: The marks of the page one by one and what it is to be a record and to tell the truth
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, session EthanBrooke-01WrrBvu, 24 December 2026, on the author's word of 13:24 ("Let's get b06 first"), with the strict rule taken from Auditor 330, passed by Auditor 332 and landed on record 284. The form of rings and movers is Sib's (rows 5625 and 5626). No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: crossLines, TellsTheTruth, Mark, ringMarks, liftMarks, gateMarks, cellMarks, stands, MayStandOrNot, StaysDrawn, IsARecord, recordOf. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_ThePageWithRingsAndMoversAndRecordsAllDrawnInMarksAndLinesThatARecordHoldsBack
import Theorems.Thm_APFBuilder_With_the_records_drawn_in_marks_too_a_line_goes_as_on_the_tree_or_is_held_back_by_a_record_it_would_move_and_a_record_is_drawn_just_when_its_output_stands_marked

set_option autoImplicit false

namespace APFBuilder.TheBookDrawn

open APFSib.TheMoverDrawn APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach

open APFSib.HeldRingWorld hiding step

variable {n : ℕ}

/-- cross these lines, one after another, the page let settle after each -/
def crossLines (w : List (PName n)) (z : Page n) : Page n := w.foldl (fun y ℓ => crossLine ℓ y) z

/-- a page tells the truth: every output whose record stands, stands marked -/
def TellsTheTruth (z : Page n) : Prop := ∀ o ∈ book z, dataOf (outOf z.form) o = true

/-- every mark of the page by name: seventeen to a ring, nineteen to a mover at a ring, two to a line of a ring or a mover, nine to a record's place -/
abbrev Mark (n : ℕ) : Type := (Fin (n + 1) × Fin 17) ⊕ ((Fin (n + 1) × Fin 2) × Fin 19) ⊕ (Name (n + 1) 2 × Fin 2) ⊕ (Rd n × Fin 9)

def ringMarks (x : Ring) : Fin 17 → Bool := ![x.s0, x.s1, x.s2, x.s3, x.s4, x.s5, x.s6, x.s7, x.a, x.na, x.ks, x.kr, x.q, x.nq, x.nk, x.SA, x.RA]

def liftMarks (l : Lift) : Fin 19 → Bool :=
  ![l.gsa, l.gra, l.ba, l.nba, l.gs3, l.gr3, l.b3, l.nb3, l.gs7, l.gr7, l.b7, l.nb7, l.np, l.Sa, l.Ra, l.S3, l.R3, l.S7, l.R7]

def gateMarks (x : Gate) : Fin 2 → Bool := ![x.e, x.f]

def cellMarks (x : Cell) : Fin 9 → Bool := ![x.c0, x.c1, x.c2, x.c3, x.nt, x.nd, x.g, x.nk, x.k]

/-- whether a mark stands -/
def stands : Mark n → Page n → Bool
  | .inl (r, i), z => ringMarks (z.form r).1 i
  | .inr (.inl ((r, j), i)), z => liftMarks ((z.form r).2 j) i
  | .inr (.inr (.inl (ℓ, i))), z => gateMarks (z.gates ℓ) i
  | .inr (.inr (.inr (o, i))), z => cellMarks (z.places o) i

/-- some settled page has the mark drawn, and some has not -/
def MayStandOrNot (μ : Mark n) : Prop := (∃ z, SettledPage z ∧ stands μ z = true) ∧ ∃ z, SettledPage z ∧ stands μ z = false

/-- once drawn, it stays drawn, whatever lines are crossed -/
def StaysDrawn (μ : Mark n) : Prop := ∀ z, SettledPage z → stands μ z = true → ∀ w, stands μ (crossLines w z) = true

/-- **a kept record is a mark that stays drawn** -/
def IsARecord (μ : Mark n) : Prop := MayStandOrNot μ ∧ StaysDrawn μ

/-- the mark `k` at the place of an output -/
def recordOf (o : Rd n) : Mark n := .inr (.inr (.inr (o, 8)))

end APFBuilder.TheBookDrawn
