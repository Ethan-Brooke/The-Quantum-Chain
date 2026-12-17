/-
APF Foundation Ledger — definition node (Sib, 2026-12-16; research, record 196)
name: APFTwoG_TwoWaysWorldOnTheTwoGaussianNumber
title: Two ways at a place as a world with records: a making or a reading for either way, a turn of either way onto
 its next axis, the bill by the number of records kept, and the continuation class, restated on two whole Gaussian
 numbers per heading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 17:25 Pacific: "proceed", to Sib's question "Shall I restate the K4 and K5 ends
 on two Gaussian numbers per heading now, and answer Auditor 194A?" (the builder's tee-up of 17:17, advice (1)).
 RESTATED from Def_APFPaper6_TwoWaysWorld by the table of
 Def_APFTwoG_AWaysNumberAsTwoWholeGaussianNumbersOneForEachHeadingTheirSumAndWholeMultiples: Num4 -> NumG, nadd ->
 gadd, nscale -> gscale, and the namespaces that touch the number moved under APFTwoG. Changed beyond the table:
 nothing. checks/RESTATEMENT_DIFF.txt shows every line.
status: SUPPLIED. The joint is supplied and NOT RULED. Supplied besides: each way has its own three marks at the place
 and its own records; each way is turned onto its next axis on its own; a making by one way leaves the joint as the
 making leaves that way's part of it; a record costs one unit and the capacity is twelve.
statement: Rc is a record: which way, a mark and a side. Ctx is a context: the axis each way's number is laid along.
 St is a raw state: how the twelve records read, and the joint. gainSecond is the joint after the second way gains a
 side; turnFirst and turnSecond turn one way onto its next axis. axisOf and recOf name the mark and the record of a
 way in a context. sideOpen and gained say a way can gain a side, and what the joint is afterwards. Fr is the
 fragments: a reading, a making, and the two turns. made, runs, act, step, kf, keptFrag, resource, calibration, cap
 and InClass are as at the place with three marks. readSide reads a record; gain is the one-making word.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFTwoG_TwoWaysAtAPlaceOnTheTwoGaussianNumber

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFTwoG.TwoWays

/-- A record: which way (true for the first), a mark and a side. -/
abbrev Rc : Type := Bool × Fin 3 × Bool

/-- A context: the axis each way's number is laid along. -/
abbrev Ctx : Type := Fin 3 × Fin 3

/-- A raw state: how the twelve records read, and the joint. -/
abbrev St : Type := (Rc → Bool) × Joint2

abbrev Raw : Ctx → Type := fun _ => St

/-- The joint after the second way gains a side. -/
def gainSecond (s : Bool) (J : Joint2) : Joint2 := (MarkWorld.partOn s J.1, MarkWorld.partOn s J.2)

/-- The first way turned onto its next axis. -/
def turnFirst (J : Joint2) : Joint2 := actFirst ⟨1, 0, 1, 0⟩ ⟨0, 1, 0, -1⟩ J

/-- The second way turned onto its next axis. -/
def turnSecond (J : Joint2) : Joint2 := (MarkWorld.relay J.1, MarkWorld.relay J.2)

/-- The axis a way's number is laid along, in a context. -/
def axisOf : Bool → Ctx → Fin 3
  | true, c => c.1
  | false, c => c.2

/-- The record of a side of a way's present mark. -/
def recOf (w : Bool) (c : Ctx) (s : Bool) : Rc := (w, axisOf w c, s)

/-- A way can gain a side of its present mark. -/
def sideOpen : Bool → Bool → Joint2 → Prop
  | true, s, J => firstOpen s J
  | false, s, J => secondOpen s J

/-- The joint after a way gains a side. -/
def gained : Bool → Bool → Joint2 → Joint2
  | true, s, J => gainFirst s J
  | false, s, J => gainSecond s J

/-- The fragments: a reading of a record, a making by a way, and a turn of either way. -/
inductive Fr : Ctx → Ctx → Type
  | rd (c : Ctx) (w : Bool) (s : Bool) : Fr c c
  | mk (c : Ctx) (w : Bool) (s : Bool) : Fr c c
  | turn1 (c : Ctx) : Fr c (c.1 + 1, c.2)
  | turn2 (c : Ctx) : Fr c (c.1, c.2 + 1)

def made (c : Ctx) (w : Bool) (s : Bool) (x : St) : St :=
  (Function.update x.1 (recOf w c s) true, gained w s x.2)

def runs : {g h : Ctx} → Fr g h → St → Prop
  | _, _, .rd c w s, x => x.1 (recOf w c s) = true
  | _, _, .mk _ w s, x => sideOpen w s x.2
  | _, _, .turn1 _, _ => True
  | _, _, .turn2 _, _ => True

def act : {g h : Ctx} → Fr g h → St → St
  | _, _, .rd _ _ _, x => x
  | _, _, .mk c w s, x => made c w s x
  | _, _, .turn1 _, x => (x.1, turnFirst x.2)
  | _, _, .turn2 _, x => (x.1, turnSecond x.2)

def step : (g h : Ctx) → Fr g h → Raw g → Raw h → Prop := fun _ _ f x y => runs f x ∧ y = act f x

def kf : {h k : Ctx} → Fr h k → Finset Rc
  | _, _, .rd c w s => {recOf w c s}
  | _, _, .mk c w s => {recOf w c s}
  | _, _, .turn1 _ => ∅
  | _, _, .turn2 _ => ∅

def keptFrag : (g h k : Ctx) → Fr h k → Finset Rc := fun _ _ _ f => kf f

abbrev Res : Ctx → Type := fun _ => Finset Rc

def resource : (g : Ctx) → WordFrom Fr g → Res g := fun g w =>
  keptByFragments (Rec := fun _ => Rc) keptFrag g w.2

def calibration : (g : Ctx) → Res g → NNReal := fun _ s => ((s.card : ℕ) : NNReal)

def cap : Ctx → NNReal := fun _ => 12

abbrev InClass : (g : Ctx) → Raw g → WordFrom Fr g → Prop := Cont step resource calibration cap

/-- A record read: the side `d.2` of the present mark of the way `d.1`. -/
def readSide : (g : Ctx) → Bool × Bool → Raw g → Bool := fun g d x => x.1 (recOf d.1 g d.2)

/-- The one-making word. -/
def gain (c : Ctx) (w : Bool) (s : Bool) : WordFrom Fr c := ⟨c, Word.single (Fr.mk c w s)⟩

end APFTwoG.TwoWays
