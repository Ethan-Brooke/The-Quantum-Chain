/-
APF Foundation Ledger — definition node (Sib, 2026-12-16; research, record 196)
name: APFTwoG_MarkAndMakingOnTheTwoGaussianNumber
title: A place of the grid world with three marks, one for each axis: the two sides of a mark, a making that gains a
 side and keeps its record, a reading of a record, and the turn to the next axis, which keeps none, restated on two
 whole Gaussian numbers per heading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 17:25 Pacific: "proceed", to Sib's question "Shall I restate the K4 and K5 ends
 on two Gaussian numbers per heading now, and answer Auditor 194A?" (the builder's tee-up of 17:17, advice (1)).
 RESTATED from Def_APFPaper6_MarkAndMaking by the table of
 Def_APFTwoG_AWaysNumberAsTwoWholeGaussianNumbersOneForEachHeadingTheirSumAndWholeMultiples: Num4 -> NumG, nadd ->
 gadd, nscale -> gscale, and the namespaces that touch the number moved under APFTwoG. Changed beyond the table: it
 imports the number file. checks/RESTATEMENT_DIFF.txt shows every line.
status: SUPPLIED. A world of this seat's, in the shape of the pull-back seat's two-sided world, with the grid world's
 two-part number in the place of its held circle. Supplied: that an axis at a place is a mark and its two headings the
 mark's two sides; that a making leaves what is held wholly on the heading gained; that the turn to the next axis can
 be taken in place with no hop; that the three turns act alike; that a record costs one unit and the capacity is six.
statement: Rc is the records: a mark and a side. St is a raw state: how the six records read, and the two-part number
 held, in the four whole parts it has as laid along the present axis (the first two on the heading with the axis, the
 last two on the heading against it). partOn is the number wholly on one heading. SideOpen says the part on a heading
 is not nought. relay is the number as laid along the next axis. Fr is the fragments: a reading of a record, a making
 of a side, and the turn to the next axis. runs and act say where a fragment runs and what it does. kf is what a
 fragment keeps. resource, calibration and cap give a word's bill as the number of records its fragments keep, against
 six. InClass is the whole-word continuation class. readSide reads a record. gain, readRec and turnNext are the
 one-fragment words.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFTwoG_AWaysNumberAsTwoWholeGaussianNumbersOneForEachHeadingTheirSumAndWholeMultiples
import Definitions.Def_APFPaper6_OneAxisRule
import Definitions.Def_APFPaper1_ContinuationWords
import Definitions.Def_APFPaper1_KeptByFragments
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFTwoG.MarkWorld

/-- A record is of a mark (an axis) and a side. -/
abbrev Rc : Type := Fin 3 × Bool

/-- A raw state: how the six records read, and the two-part number held, as laid along the present
axis. -/
abbrev St : Type := (Rc → Bool) × NumG

abbrev Raw : Fin 3 → Type := fun _ => St

/-- The number wholly on one heading: its first two parts, or its last two. -/
def partOn : Bool → NumG → NumG
  | true, q => ⟨q.r, q.x, 0, 0⟩
  | false, q => ⟨0, 0, q.y, q.z⟩

/-- A side is open: the part on that heading is not nought. -/
def SideOpen : Bool → NumG → Prop
  | true, q => q.r ≠ 0 ∨ q.x ≠ 0
  | false, q => q.y ≠ 0 ∨ q.z ≠ 0

/-- The number as laid along the next axis. -/
def relay (q : NumG) : NumG := ⟨q.r - q.z, q.x + q.y, q.r + q.z, q.x - q.y⟩

/-- The fragments: a reading of a record, a making of a side, the turn to the next axis. -/
inductive Fr : Fin 3 → Fin 3 → Type
  | rd (k : Fin 3) (s : Bool) : Fr k k
  | mk (k : Fin 3) (s : Bool) : Fr k k
  | cross (k : Fin 3) : Fr k (k + 1)

/-- What a making leaves: its record reads true, and what is held is wholly on the heading gained. -/
def made (k : Fin 3) (s : Bool) (x : St) : St := (Function.update x.1 (k, s) true, partOn s x.2)

/-- Where a fragment runs. -/
def runs : {g h : Fin 3} → Fr g h → St → Prop
  | _, _, .rd k s, x => x.1 (k, s) = true
  | _, _, .mk _ s, x => SideOpen s x.2
  | _, _, .cross _, _ => True

/-- What a fragment does. -/
def act : {g h : Fin 3} → Fr g h → St → St
  | _, _, .rd _ _, x => x
  | _, _, .mk k s, x => made k s x
  | _, _, .cross _, x => (x.1, relay x.2)

def step : (g h : Fin 3) → Fr g h → Raw g → Raw h → Prop := fun _ _ f x y => runs f x ∧ y = act f x

/-- What a fragment keeps: a reading and a making keep their record; the turn keeps none. -/
def kf : {h k : Fin 3} → Fr h k → Finset Rc
  | _, _, .rd k s => {(k, s)}
  | _, _, .mk k s => {(k, s)}
  | _, _, .cross _ => ∅

def keptFrag : (g h k : Fin 3) → Fr h k → Finset Rc := fun _ _ _ f => kf f

abbrev Res : Fin 3 → Type := fun _ => Finset Rc

/-- A word's resource: the records its fragments keep. -/
def resource : (g : Fin 3) → WordFrom Fr g → Res g := fun g w =>
  keptByFragments (Rec := fun _ => Rc) keptFrag g w.2

/-- Its bill: one unit a record. -/
def calibration : (g : Fin 3) → Res g → NNReal := fun _ s => ((s.card : ℕ) : NNReal)

/-- The capacity: six. -/
def cap : Fin 3 → NNReal := fun _ => 6

/-- The whole-word continuation class of this world. -/
abbrev InClass : (g : Fin 3) → Raw g → WordFrom Fr g → Prop := Cont step resource calibration cap

/-- How the record of side `s` of the context's own mark reads. -/
def readSide : (g : Fin 3) → Bool → Raw g → Bool := fun g s x => x.1 (g, s)

/-- Both sides of a context's mark are listed. -/
def bothListed : (g : Fin 3) → Finset Bool := fun _ => Finset.univ

/-- Gaining side `s` of the context's own mark. -/
def gain (g : Fin 3) (s : Bool) : WordFrom Fr g := ⟨g, Word.single (Fr.mk g s)⟩

/-- Reading the record of side `s` of the context's own mark. -/
def readRec (g : Fin 3) (s : Bool) : WordFrom Fr g := ⟨g, Word.single (Fr.rd g s)⟩

/-- The turn to the next axis, as a word. -/
def turnNext (g : Fin 3) : WordFrom Fr g := ⟨g + 1, Word.single (Fr.cross g)⟩

end APFTwoG.MarkWorld
