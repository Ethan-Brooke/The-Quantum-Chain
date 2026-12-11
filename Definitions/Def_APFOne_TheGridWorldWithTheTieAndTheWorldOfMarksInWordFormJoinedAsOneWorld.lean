/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFOne_TheGridWorldWithTheTieAndTheWorldOfMarksInWordFormJoinedAsOneWorld
title: The grid world with the tie and the world of marks in word form joined as one world: contexts, states and records side by side, each world's fragments acting on its own half, one coupled step that knocks both modulators and turns the grid's field by the unit, and one capacity for the whole
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 18:52 Pacific time: "Can we out the two biggest worlds together
 into one world that all works together? And then keep building off of it?" A direction. No ruling.
 The two worlds: APFPaper6.TiedGrid (Def_APFPaper6_TheTieAsAWord, Def_APFPaper6_TiedGridSourceData) and
 APFMark.Words (Def_APFMark_TheWorldOfMarksWithWordsOfWiresAndReadings). Both are built on
 Def_APFPaper1_ContinuationWords. The coupling is the reading of pass 215: two modulators read as the
 number of a place, and a knock of both read as the turn in place by the unit.
status: SUPPLIED definitions. Choices made here, each a choice and not derived: (1) the capacity of a
 joined context is the grid's capacity plus the number of places of the marks' context; (2) the coupled
 step exists only at the context of two modulators, and on the grid it turns every number of the field by
 the unit and touches no record; (3) the coupled step keeps what the two knock wires of the marks keep, and
 no record of the grid. Each world's own fragments keep what they keep alone. No declared input is
 consumed; the declared forms are not checked here.
statement: Ctx; St; Rec; instDecEqRec; uTurn; turnJ; turnField; Fr; runs; act; step; keptFrag; resource; calibration;
 cap; InClass; liftGrid; liftMarks; Agree; knockBothWord.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFPaper6_TiedGridSourceData
import Definitions.Def_APFMark_TheSourceDataOfTheWorldOfMarksInWordForm
import Definitions.Def_APFMark_TwoModulatorsReadAsTheNumberOfAPlaceOfTheGridWorld
import Definitions.Def_APFMark_TwoModulatorsInOneContext
import Definitions.Def_APFPaper6_ATurnInPlace
import Definitions.Def_APFPaper6_PairsOfWays3

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFOne

abbrev GCtx : Type := APFPaper6.TiedGrid.Ctx
abbrev MCtx : Type := APFMark.Words.Ctx

/-- A context of the one world: a context of the grid and a context of the marks. -/
abbrev Ctx : Type := GCtx × MCtx

/-- A state: a state of the grid and a state of the marks' context. -/
abbrev St (g : Ctx) : Type := APFPaper6.TiedGrid.St × APFMark.Words.St g.2

/-- A record of a context: a record of the grid, or a record of a place of the marks' context. -/
abbrev Rec (g : Ctx) : Type := APFPaper6.TiedGrid.Rc ⊕ Fin (g.2.dims.1 + 1)

instance instDecEqRec (g : Ctx) : DecidableEq (Rec g) :=
  @instDecidableEqSum _ _ (inferInstance : DecidableEq APFPaper6.TiedGrid.Rc)
    (inferInstance : DecidableEq (Fin (g.2.dims.1 + 1)))

/-- The unit by which the grid turns. -/
def uTurn : Num4 := ⟨0, 1, 0, 0⟩

/-- A joint of two ways, both turned in place by the unit. -/
def turnJ (J : APFPaper6.TwoWays.Joint2) : APFPaper6.TwoWays.Joint2 :=
  (turnInPlace uTurn J.1, turnInPlace uTurn J.2)

/-- The grid's field, every joint turned in place by the unit. -/
def turnField (Ψ : APFPaper6.TwoWaysGrid.JField) : APFPaper6.TwoWaysGrid.JField :=
  fun p q => turnJ (Ψ p q)

/-- The fragments of the one world: a fragment of the grid, acting on the grid's half; a fragment of the
marks, acting on the marks' half; and, at the context of two modulators, the coupled step. -/
inductive Fr : Ctx → Ctx → Type
  | grid {a a' : GCtx} (b : MCtx) (f : APFPaper6.TiedGrid.Fr a a') : Fr (a, b) (a', b)
  | marks (a : GCtx) {b b' : MCtx} (f : APFMark.Words.Fr b b') : Fr (a, b) (a, b')
  | knockBoth (a : GCtx) : Fr (a, APFMark.Inside.twoModulators) (a, APFMark.Inside.twoModulators)

/-- Where a fragment runs: each world's fragment where it runs alone; the coupled step from every state. -/
def runs : {g h : Ctx} → Fr g h → St g → Prop
  | _, _, .grid _ f, x => APFPaper6.TiedGrid.runs f x.1
  | _, _, .marks _ f, x => APFMark.Words.runs f x.2
  | _, _, .knockBoth _, _ => True

/-- What a fragment makes of a state. -/
def act : {g h : Ctx} → Fr g h → St g → St h
  | _, _, .grid _ f, x => (APFPaper6.TiedGrid.act f x.1, x.2)
  | _, _, .marks _ f, x => (x.1, APFMark.Words.act f x.2)
  | _, _, .knockBoth _, x =>
      ((x.1.1, turnField x.1.2), APFMark.Inside.knockFirst (APFMark.Inside.knockSecond x.2))

def step : (g h : Ctx) → Fr g h → St g → St h → Prop := fun _ _ f x y => runs f x ∧ y = act f x

def inlE (g : Ctx) : APFPaper6.TiedGrid.Rc ↪ Rec g := ⟨Sum.inl, Sum.inl_injective⟩
def inrE (g : Ctx) : Fin (g.2.dims.1 + 1) ↪ Rec g := ⟨Sum.inr, Sum.inr_injective⟩

/-- What a fragment keeps, as records of the context `g` whose ledger is read: a grid fragment what it
keeps in the grid; a marks fragment what it keeps in the marks' ledger of `g`; the coupled step what the
two knock wires keep in that ledger, and no record of the grid. -/
noncomputable def keptFrag (g : Ctx) : (h k : Ctx) → Fr h k → Finset (Rec g)
  | _, _, .grid _ f => (APFPaper6.TiedGrid.kf f).map (inlE g)
  | _, _, @Fr.marks _ b b' f => (APFMark.Words.keptFrag g.2 b b' f).map (inrE g)
  | _, _, .knockBoth _ =>
      (APFMark.Words.keptFrag g.2 _ _
          (APFMark.Words.Fr.wire APFMark.Inside.twoModulators APFMark.Inside.knockFirstWire) ∪
        APFMark.Words.keptFrag g.2 _ _
          (APFMark.Words.Fr.wire APFMark.Inside.twoModulators APFMark.Inside.knockSecondWire)).map
        (inrE g)

abbrev Res : Ctx → Type := fun g => Finset (Rec g)

noncomputable def resource : (g : Ctx) → WordFrom Fr g → Res g := fun g w =>
  keptByFragments (Rec := Rec) keptFrag g w.2

/-- One unit a record, as in both worlds. -/
def calibration : (g : Ctx) → Res g → NNReal := fun _ s => ((s.card : ℕ) : NNReal)

/-- One capacity for a joined context: the grid's, given, plus the number of places of the marks. -/
noncomputable def cap (C : NNReal) : Ctx → NNReal := fun g => C + APFMark.Words.cap g.2

noncomputable abbrev InClass (C : NNReal) : (g : Ctx) → St g → WordFrom Fr g → Prop :=
  Cont step resource calibration (cap C)

/-- A word of the grid, carried into the one world beside a context of the marks. -/
def liftGrid (b : MCtx) : {a a' : GCtx} → Word APFPaper6.TiedGrid.Fr a a' → Word Fr (a, b) (a', b)
  | _, _, Word.nil a => Word.nil (a, b)
  | _, _, Word.cons f w => Word.cons (Fr.grid b f) (liftGrid b w)

/-- A word of the marks, carried into the one world beside a context of the grid. -/
def liftMarks (a : GCtx) : {b b' : MCtx} → Word APFMark.Words.Fr b b' → Word Fr (a, b) (a, b')
  | _, _, Word.nil b => Word.nil (a, b)
  | _, _, Word.cons f w => Word.cons (Fr.marks a f) (liftMarks a w)

/-- In step at a pair of places: the first way's number there is what the two modulators read as. -/
def Agree (a : GCtx) (p0 q0 : V3) (x : St (a, APFMark.Inside.twoModulators)) : Prop :=
  (x.1.2 p0 q0).1 =
    APFMark.Inside.numOfTwo (APFMark.Inside.firstOf x.2) (APFMark.Inside.secondOf x.2)

/-- The word of the marks that knocks the second place and then the first, as two wires. -/
def knockBothWord : Word APFMark.Words.Fr APFMark.Inside.twoModulators APFMark.Inside.twoModulators :=
  Word.cons (APFMark.Words.Fr.wire APFMark.Inside.twoModulators APFMark.Inside.knockSecondWire)
    (Word.cons (APFMark.Words.Fr.wire APFMark.Inside.twoModulators APFMark.Inside.knockFirstWire)
      (Word.nil _))

end APFOne
