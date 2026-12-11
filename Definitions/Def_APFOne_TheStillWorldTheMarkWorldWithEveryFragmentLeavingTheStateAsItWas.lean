/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-28; not gated, not reviewed)
name: APFOne_TheStillWorldTheMarkWorldWithEveryFragmentLeavingTheStateAsItWas
title: The still world: the mark world of Paper 6 with every fragment, the reading, the making and the turn, leaving the raw state as it was
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 14:55 Pacific: "File this as the close-out plan and start"; the plan
 (Amendment F, item 1), the from-the-inputs check as put to him at 11:57 and in this seat's advice on the point of
 order: re-run the world where nothing moves against inputs revision 2026-11-20.2. FOUNDATION_INPUTS at
 2026-11-20.2 (sha256 05c831bf...), its six commitments. The mark world of Paper 6 and its files of passes 95 to 99,
 from which this file is made.
status: SUPPLIED definitions: the mark world with every fragment leaving the state as it was. Nothing is derived from
 the inputs.
statement: in words.
 1. Every definition of Def_APFPaper6_MarkAndMaking, word for word, in namespace APFOne.StillWorld, but one.
 2. act: every fragment leaves the raw state as it was. Where a fragment runs is unchanged, and so is what it keeps.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_OneAxisRule
import Definitions.Def_APFPaper1_ContinuationWords
import Definitions.Def_APFPaper1_KeptByFragments
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFOne.StillWorld

/-- A record is of a mark (an axis) and a side. -/
abbrev Rc : Type := Fin 3 × Bool

/-- A raw state: how the six records read, and the two-part number held, as laid along the present
axis. -/
abbrev St : Type := (Rc → Bool) × Num4

abbrev Raw : Fin 3 → Type := fun _ => St

/-- The number wholly on one heading: its first two parts, or its last two. -/
def partOn : Bool → Num4 → Num4
  | true, q => ⟨q.r, q.x, 0, 0⟩
  | false, q => ⟨0, 0, q.y, q.z⟩

/-- A side is open: the part on that heading is not nought. -/
def SideOpen : Bool → Num4 → Prop
  | true, q => q.r ≠ 0 ∨ q.x ≠ 0
  | false, q => q.y ≠ 0 ∨ q.z ≠ 0

/-- The number as laid along the next axis. -/
def relay (q : Num4) : Num4 := ⟨q.r - q.z, q.x + q.y, q.r + q.z, q.x - q.y⟩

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
  | _, _, .mk _ _, x => x
  | _, _, .cross _, x => x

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

end APFOne.StillWorld
