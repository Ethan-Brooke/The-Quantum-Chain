/-
APF Foundation Ledger — definition node (Sib, 2026-12-16; research, record 196)
name: APFTwoG_TwoWaysOnTheGridOnTheTwoGaussianNumber
title: Two ways on the grid: what the two hold for each pair of places, a record of the rule for each way, a making by
 each way at a place, the records and the bill, the pair of two fields, and the mirror image of a field, restated on
 two whole Gaussian numbers per heading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 17:25 Pacific: "proceed", to Sib's question "Shall I restate the K4 and K5 ends
 on two Gaussian numbers per heading now, and answer Auditor 194A?" (the builder's tee-up of 17:17, advice (1)).
 RESTATED from Def_APFPaper6_TwoWaysOnTheGrid by the table of
 Def_APFTwoG_AWaysNumberAsTwoWholeGaussianNumbersOneForEachHeadingTheirSumAndWholeMultiples: Num4 -> NumG, nadd ->
 gadd, nscale -> gscale, and the namespaces that touch the number moved under APFTwoG. Changed beyond the table:
 mirrorField is dropped, with the import of the eight-kinds file: it uses MarkWorld.flipNum, and no end reaches it.
 checks/RESTATEMENT_DIFF.txt shows every line.
status: SUPPLIED. The joint at each pair of places is the joint the author ruled for one place; that two things at two
 different places hold such a joint is this seat's step and is NOT RULED. Each way moves by the one-axis rule on its
 own; a making by a way at a place leaves that way at that place; a record costs one unit; the capacity is given.
statement: JField gives a joint for each pair of places, the first way's and the second way's. swapJ exchanges the two
 ways in a joint. tickSecond and tickFirst are one record of the rule for the second way and for the first. pairF is
 the pair of two ways' fields. madeFirstF and madeSecondF are what a making by a way at a place leaves; openFirstAt
 and openSecondAt say a side can be gained there. Fr has readings, makings and a record of the rule for each way. negP
 is the opposite place and mirrorField the mirror image of a field seen from the opposite place.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFTwoG_TwoWaysWorldOnTheTwoGaussianNumber
import Definitions.Def_APFTwoG_MarksOnTheGridOnTheTwoGaussianNumber

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFTwoG.TwoWaysGrid

/-- What two ways hold on the grid: a joint for each pair of places. -/
abbrev JField : Type := V3 → V3 → TwoWays.Joint2

/-- The axis each way's number is laid along. -/
abbrev Ctx : Type := Fin 3 × Fin 3

/-- A record: which way, a place, a mark and a side. -/
abbrev Rc : Type := Bool × V3 × Fin 3 × Bool

abbrev St : Type := (Rc → Bool) × JField

abbrev Raw : Ctx → Type := fun _ => St

/-- The joint that holds nothing. -/
def zeroJ : TwoWays.Joint2 := (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)

/-- A joint with the two ways exchanged. -/
def swapJ (J : TwoWays.Joint2) : TwoWays.Joint2 :=
  (⟨J.1.r, J.1.x, J.2.r, J.2.x⟩, ⟨J.1.y, J.1.z, J.2.y, J.2.z⟩)

/-- One record of the rule for the second way, onto its axis `k`. -/
def tickSecond (k : Fin 3) (Ψ : JField) : JField := fun p q =>
  (MarkGrid.tickField k (fun q' => (Ψ p q').1) q, MarkGrid.tickField k (fun q' => (Ψ p q').2) q)

/-- One record of the rule for the first way, onto its axis `k`. -/
def tickFirst (k : Fin 3) (Ψ : JField) : JField := fun p q =>
  swapJ (MarkGrid.tickField k (fun p' => (swapJ (Ψ p' q)).1) p,
    MarkGrid.tickField k (fun p' => (swapJ (Ψ p' q)).2) p)

/-- The pair of two ways' fields. -/
def pairF (ψ φ : V3 → NumG) : JField := fun p q => TwoWays.pairOf (ψ p) (φ q)

/-- What a making by the first way at a place leaves: the first way is at that place, on the side
gained. -/
def madeFirstF (p : V3) (s : Bool) (Ψ : JField) : JField := fun p' q =>
  if p' = p then TwoWays.gainFirst s (Ψ p q) else zeroJ

/-- What a making by the second way at a place leaves. -/
def madeSecondF (q : V3) (t : Bool) (Ψ : JField) : JField := fun p q' =>
  if q' = q then TwoWays.gainSecond t (Ψ p q) else zeroJ

/-- The first way can gain a side at a place: somewhere the second way may be, the joint has a part
there. -/
def openFirstAt (p : V3) (s : Bool) (Ψ : JField) : Prop := ∃ q : V3, TwoWays.firstOpen s (Ψ p q)

/-- The second way can gain a side at a place. -/
def openSecondAt (q : V3) (t : Bool) (Ψ : JField) : Prop := ∃ p : V3, TwoWays.secondOpen t (Ψ p q)

def openAt : Bool → V3 → Bool → JField → Prop
  | true, p, s, Ψ => openFirstAt p s Ψ
  | false, q, t, Ψ => openSecondAt q t Ψ

def madeF : Bool → V3 → Bool → JField → JField
  | true, p, s, Ψ => madeFirstF p s Ψ
  | false, q, t, Ψ => madeSecondF q t Ψ

/-- The record of a side of a way's present mark at a place. -/
def recAt (w : Bool) (c : Ctx) (p : V3) (s : Bool) : Rc := (w, p, TwoWays.axisOf w c, s)

/-- The fragments: a reading of a record, a making by one way at a place, and a record of the rule for
each way. -/
inductive Fr : Ctx → Ctx → Type
  | rd (c : Ctx) (w : Bool) (p : V3) (s : Bool) : Fr c c
  | mk (c : Ctx) (w : Bool) (p : V3) (s : Bool) : Fr c c
  | tick1 (c : Ctx) : Fr c (c.1 + 1, c.2)
  | tick2 (c : Ctx) : Fr c (c.1, c.2 + 1)

def made (c : Ctx) (w : Bool) (p : V3) (s : Bool) (x : St) : St :=
  (Function.update x.1 (recAt w c p s) true, madeF w p s x.2)

def runs : {g h : Ctx} → Fr g h → St → Prop
  | _, _, .rd c w p s, x => x.1 (recAt w c p s) = true
  | _, _, .mk _ w p s, x => openAt w p s x.2
  | _, _, .tick1 _, _ => True
  | _, _, .tick2 _, _ => True

def act : {g h : Ctx} → Fr g h → St → St
  | _, _, .rd _ _ _ _, x => x
  | _, _, .mk c w p s, x => made c w p s x
  | _, _, .tick1 c, x => (x.1, tickFirst (c.1 + 1) x.2)
  | _, _, .tick2 c, x => (x.1, tickSecond (c.2 + 1) x.2)

def step : (g h : Ctx) → Fr g h → Raw g → Raw h → Prop := fun _ _ f x y => runs f x ∧ y = act f x

def kf : {h k : Ctx} → Fr h k → Finset Rc
  | _, _, .rd c w p s => {recAt w c p s}
  | _, _, .mk c w p s => {recAt w c p s}
  | _, _, .tick1 _ => ∅
  | _, _, .tick2 _ => ∅

def keptFrag : (g h k : Ctx) → Fr h k → Finset Rc := fun _ _ _ f => kf f

abbrev Res : Ctx → Type := fun _ => Finset Rc

def resource : (g : Ctx) → WordFrom Fr g → Res g := fun g w =>
  keptByFragments (Rec := fun _ => Rc) keptFrag g w.2

def calibration : (g : Ctx) → Res g → NNReal := fun _ s => ((s.card : ℕ) : NNReal)

/-- One capacity for the whole patch, to be given. -/
def cap (C : NNReal) : Ctx → NNReal := fun _ => C

abbrev InClass (C : NNReal) : (g : Ctx) → Raw g → WordFrom Fr g → Prop :=
  Cont step resource calibration (cap C)

/-- A record read: a way, a place and a side of that way's present mark. -/
def readSide : (g : Ctx) → Bool × V3 × Bool → Raw g → Bool := fun g d x =>
  x.1 (recAt d.1 g d.2.1 d.2.2)

/-- The one-making word. -/
def gain (c : Ctx) (w : Bool) (p : V3) (s : Bool) : WordFrom Fr c :=
  ⟨c, Word.single (Fr.mk c w p s)⟩

/-- The opposite place. -/
def negP (p : V3) : V3 := ⟨-p.x, -p.y, -p.z⟩

