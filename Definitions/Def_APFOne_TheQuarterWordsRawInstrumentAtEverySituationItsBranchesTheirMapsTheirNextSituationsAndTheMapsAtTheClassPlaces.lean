/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 297, 2026-11-29; not gated, not reviewed)
name: APFOne_TheQuarterWordsRawInstrumentAtEverySituationItsBranchesTheirMapsTheirNextSituationsAndTheMapsAtTheClassPlaces
title: The quarter word as a raw instrument at every situation: its 32 branches from each context, the second way's runs, each branch's map read from the world's run with the partner holding the quarter coin there, its next situation, and the table of the maps at the twelve class places
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 13:31 Pacific: "Sounds good proceed". Sib's MSG_239 (13:09): "For
 your quarterRaw. Make it a RawInst Sit, with one sum theorem and one shape theorem in the main theorem's hQ form".
 Sib's raw Def (row 153: Sit, RawInst, branchMap) and assembly Def (row 154: branchMapSecond, readCoin, scale, the
 coin at a place). This seat's Def of pass 296 (qwFour, qwMeet) and its NOTE of 11:48 (the exact run whose maps
 make the table here; pass 296's theorems check every one).
status: SUPPLIED definitions: the world's runs named, read and listed. Nothing is derived from the inputs.
statement: in words.
 1. qwBranch c j, for the 32 branches from context c, successes first: whether a success, the mark's side, the
    carrier's place less p, the partner's place less p, and the side read (the partner's on a success, the
    carrier's on a miss).
 2. qwFourSecond and qwMeetSecond: qwFour and qwMeet with the second way carrying and the first as partner.
 3. quarterK1 c p w j: with the first way carrying, a success's map is branchMap of qwMeet at its two places read on
    the partner's side; a miss's is branchMapSecond of qwFour at the carrier's place and p, read on the carrier's
    side. quarterK2 c p w j: the same with the second way carrying.
 4. quarterNext s j: a success ends with the same way carrying, at context c + 1, at the carrier's place; a miss
    with the other way carrying, at context c + 1, at p.
 5. quarterRaw s: 32 branches, each scale 48 times quarterK1 or quarterK2 with the partner holding readCoin c p,
    ending at quarterNext s j.
 6. qwKtab c x y j: the 32 maps at the class place (x, y, 0), as Gaussian matrices, from the exact run.
 7. Dg u: the turn about the third axis by u, with Gaussian whole entries.
 8. qwGtab c x y j: the same table with Gaussian whole entries.
 9. qwRg c x y: the first success's map at the class place, a balanced quarter turn twice over.
 10. qwKap, qwAlp, qwBet c x y i: for each success i, the unit, the turn before and the sign after with which its
    map is qwKap times Dg qwAlp times qwRg times Dg qwBet.
note: The partner's coin is Sib's four-tick word from context c, moved to p (row 154); so the partner's tick is along
 c + 2 and its context after the word is c + 1. No lane. No claim that the transfer is forced, that the carrier gap
 is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheQuarterWordAsAnInstrumentTheJointAfterTheMarkAndTheCarriersFourTicksAndAfterThePartnersTick
import Definitions.Def_APFSib_TheOneWorldsCleanGadgetAndXReadingAtEverySituationThePartnersCoinThereFromTheWorldsOwnWordsMovedFromItsClassAndTheScales
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

set_option autoImplicit false

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Steering APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterWord

namespace APFOne.QuarterRaw

/-- 1. The 32 branches from context `c`, successes first. -/
def qwBranch (c : Fin 3) : Fin 32 → Bool × Bool × V3 × V3 × Bool :=
  if c = 0 then
    ![(true, true, ⟨-1, 0, -1⟩, ⟨0, 0, 1⟩, true),
    (true, true, ⟨-1, 0, -1⟩, ⟨0, 0, -1⟩, false),
    (true, true, ⟨-1, 0, 1⟩, ⟨0, 0, 1⟩, true),
    (true, true, ⟨-1, 0, 1⟩, ⟨0, 0, -1⟩, false),
    (true, true, ⟨1, 0, -1⟩, ⟨0, 0, 1⟩, true),
    (true, true, ⟨1, 0, -1⟩, ⟨0, 0, -1⟩, false),
    (true, true, ⟨1, 0, 1⟩, ⟨0, 0, 1⟩, true),
    (true, true, ⟨1, 0, 1⟩, ⟨0, 0, -1⟩, false),
    (true, false, ⟨-1, 0, -1⟩, ⟨0, 0, 1⟩, true),
    (true, false, ⟨-1, 0, -1⟩, ⟨0, 0, -1⟩, false),
    (true, false, ⟨-1, 0, 1⟩, ⟨0, 0, 1⟩, true),
    (true, false, ⟨-1, 0, 1⟩, ⟨0, 0, -1⟩, false),
    (true, false, ⟨1, 0, -1⟩, ⟨0, 0, 1⟩, true),
    (true, false, ⟨1, 0, -1⟩, ⟨0, 0, -1⟩, false),
    (true, false, ⟨1, 0, 1⟩, ⟨0, 0, 1⟩, true),
    (true, false, ⟨1, 0, 1⟩, ⟨0, 0, -1⟩, false),
    (false, true, ⟨-1, -2, -1⟩, ⟨0, 0, 0⟩, false),
    (false, true, ⟨-1, -2, 1⟩, ⟨0, 0, 0⟩, false),
    (false, true, ⟨-1, 2, -1⟩, ⟨0, 0, 0⟩, true),
    (false, true, ⟨-1, 2, 1⟩, ⟨0, 0, 0⟩, true),
    (false, true, ⟨1, -2, -1⟩, ⟨0, 0, 0⟩, false),
    (false, true, ⟨1, -2, 1⟩, ⟨0, 0, 0⟩, false),
    (false, true, ⟨1, 2, -1⟩, ⟨0, 0, 0⟩, true),
    (false, true, ⟨1, 2, 1⟩, ⟨0, 0, 0⟩, true),
    (false, false, ⟨-1, -2, -1⟩, ⟨0, 0, 0⟩, false),
    (false, false, ⟨-1, -2, 1⟩, ⟨0, 0, 0⟩, false),
    (false, false, ⟨-1, 2, -1⟩, ⟨0, 0, 0⟩, true),
    (false, false, ⟨-1, 2, 1⟩, ⟨0, 0, 0⟩, true),
    (false, false, ⟨1, -2, -1⟩, ⟨0, 0, 0⟩, false),
    (false, false, ⟨1, -2, 1⟩, ⟨0, 0, 0⟩, false),
    (false, false, ⟨1, 2, -1⟩, ⟨0, 0, 0⟩, true),
    (false, false, ⟨1, 2, 1⟩, ⟨0, 0, 0⟩, true)]
  else if c = 1 then
    ![(true, true, ⟨-1, -1, 0⟩, ⟨1, 0, 0⟩, true),
    (true, true, ⟨-1, -1, 0⟩, ⟨-1, 0, 0⟩, false),
    (true, true, ⟨-1, 1, 0⟩, ⟨1, 0, 0⟩, true),
    (true, true, ⟨-1, 1, 0⟩, ⟨-1, 0, 0⟩, false),
    (true, true, ⟨1, -1, 0⟩, ⟨1, 0, 0⟩, true),
    (true, true, ⟨1, -1, 0⟩, ⟨-1, 0, 0⟩, false),
    (true, true, ⟨1, 1, 0⟩, ⟨1, 0, 0⟩, true),
    (true, true, ⟨1, 1, 0⟩, ⟨-1, 0, 0⟩, false),
    (true, false, ⟨-1, -1, 0⟩, ⟨1, 0, 0⟩, true),
    (true, false, ⟨-1, -1, 0⟩, ⟨-1, 0, 0⟩, false),
    (true, false, ⟨-1, 1, 0⟩, ⟨1, 0, 0⟩, true),
    (true, false, ⟨-1, 1, 0⟩, ⟨-1, 0, 0⟩, false),
    (true, false, ⟨1, -1, 0⟩, ⟨1, 0, 0⟩, true),
    (true, false, ⟨1, -1, 0⟩, ⟨-1, 0, 0⟩, false),
    (true, false, ⟨1, 1, 0⟩, ⟨1, 0, 0⟩, true),
    (true, false, ⟨1, 1, 0⟩, ⟨-1, 0, 0⟩, false),
    (false, true, ⟨-1, -1, -2⟩, ⟨0, 0, 0⟩, false),
    (false, true, ⟨-1, -1, 2⟩, ⟨0, 0, 0⟩, true),
    (false, true, ⟨-1, 1, -2⟩, ⟨0, 0, 0⟩, false),
    (false, true, ⟨-1, 1, 2⟩, ⟨0, 0, 0⟩, true),
    (false, true, ⟨1, -1, -2⟩, ⟨0, 0, 0⟩, false),
    (false, true, ⟨1, -1, 2⟩, ⟨0, 0, 0⟩, true),
    (false, true, ⟨1, 1, -2⟩, ⟨0, 0, 0⟩, false),
    (false, true, ⟨1, 1, 2⟩, ⟨0, 0, 0⟩, true),
    (false, false, ⟨-1, -1, -2⟩, ⟨0, 0, 0⟩, false),
    (false, false, ⟨-1, -1, 2⟩, ⟨0, 0, 0⟩, true),
    (false, false, ⟨-1, 1, -2⟩, ⟨0, 0, 0⟩, false),
    (false, false, ⟨-1, 1, 2⟩, ⟨0, 0, 0⟩, true),
    (false, false, ⟨1, -1, -2⟩, ⟨0, 0, 0⟩, false),
    (false, false, ⟨1, -1, 2⟩, ⟨0, 0, 0⟩, true),
    (false, false, ⟨1, 1, -2⟩, ⟨0, 0, 0⟩, false),
    (false, false, ⟨1, 1, 2⟩, ⟨0, 0, 0⟩, true)]
  else
    ![(true, true, ⟨0, -1, -1⟩, ⟨0, 1, 0⟩, true),
    (true, true, ⟨0, -1, -1⟩, ⟨0, -1, 0⟩, false),
    (true, true, ⟨0, -1, 1⟩, ⟨0, 1, 0⟩, true),
    (true, true, ⟨0, -1, 1⟩, ⟨0, -1, 0⟩, false),
    (true, true, ⟨0, 1, -1⟩, ⟨0, 1, 0⟩, true),
    (true, true, ⟨0, 1, -1⟩, ⟨0, -1, 0⟩, false),
    (true, true, ⟨0, 1, 1⟩, ⟨0, 1, 0⟩, true),
    (true, true, ⟨0, 1, 1⟩, ⟨0, -1, 0⟩, false),
    (true, false, ⟨0, -1, -1⟩, ⟨0, 1, 0⟩, true),
    (true, false, ⟨0, -1, -1⟩, ⟨0, -1, 0⟩, false),
    (true, false, ⟨0, -1, 1⟩, ⟨0, 1, 0⟩, true),
    (true, false, ⟨0, -1, 1⟩, ⟨0, -1, 0⟩, false),
    (true, false, ⟨0, 1, -1⟩, ⟨0, 1, 0⟩, true),
    (true, false, ⟨0, 1, -1⟩, ⟨0, -1, 0⟩, false),
    (true, false, ⟨0, 1, 1⟩, ⟨0, 1, 0⟩, true),
    (true, false, ⟨0, 1, 1⟩, ⟨0, -1, 0⟩, false),
    (false, true, ⟨-2, -1, -1⟩, ⟨0, 0, 0⟩, false),
    (false, true, ⟨-2, -1, 1⟩, ⟨0, 0, 0⟩, false),
    (false, true, ⟨-2, 1, -1⟩, ⟨0, 0, 0⟩, false),
    (false, true, ⟨-2, 1, 1⟩, ⟨0, 0, 0⟩, false),
    (false, true, ⟨2, -1, -1⟩, ⟨0, 0, 0⟩, true),
    (false, true, ⟨2, -1, 1⟩, ⟨0, 0, 0⟩, true),
    (false, true, ⟨2, 1, -1⟩, ⟨0, 0, 0⟩, true),
    (false, true, ⟨2, 1, 1⟩, ⟨0, 0, 0⟩, true),
    (false, false, ⟨-2, -1, -1⟩, ⟨0, 0, 0⟩, false),
    (false, false, ⟨-2, -1, 1⟩, ⟨0, 0, 0⟩, false),
    (false, false, ⟨-2, 1, -1⟩, ⟨0, 0, 0⟩, false),
    (false, false, ⟨-2, 1, 1⟩, ⟨0, 0, 0⟩, false),
    (false, false, ⟨2, -1, -1⟩, ⟨0, 0, 0⟩, true),
    (false, false, ⟨2, -1, 1⟩, ⟨0, 0, 0⟩, true),
    (false, false, ⟨2, 1, -1⟩, ⟨0, 0, 0⟩, true),
    (false, false, ⟨2, 1, 1⟩, ⟨0, 0, 0⟩, true)]

/-- 2. The joint after the mark and the carrier's four ticks, the second way carrying. -/
def qwFourSecond (c : Fin 3) (P : V3) (u : Bool) (v w : Num4) : APFPaper6.TwoWaysGrid.JField :=
  APFOne.TubeJoint.runSecond APFOne.TubeForm.tubeFormLinks
    ((APFOne.TicksAsWords.axesFrom c 4).map APFOne.Mirror.OneStep.tick)
    (APFPaper6.TwoWaysGrid.madePairF P u (APFPaper6.TwoWaysGrid.pairF (onlyAt P w) (onlyAt P v)))

/-- 2. The same, then the partner's tick, the first way being the partner. -/
def qwMeetSecond (c : Fin 3) (P : V3) (u : Bool) (v w : Num4) : APFPaper6.TwoWaysGrid.JField :=
  APFSib.Links.tickFirstThrough (c + 2) (APFOne.TubeForm.tubeFormLinks (c + 2)) (qwFourSecond c P u v w)

/-- 3. Each branch's map, the first way carrying. -/
def quarterK1 (c : Fin 3) (p : V3) (w : Num4) (j : Fin 32) : M2 :=
  if (qwBranch c j).1 then
    branchMap (fun v => qwMeet c p (qwBranch c j).2.1 v w) (APFOne.TubeForm.vadd p (qwBranch c j).2.2.1)
      (APFOne.TubeForm.vadd p (qwBranch c j).2.2.2.1) (qwBranch c j).2.2.2.2
  else
    branchMapSecond (fun v => qwFour c p (qwBranch c j).2.1 v w) (APFOne.TubeForm.vadd p (qwBranch c j).2.2.1) p
      (qwBranch c j).2.2.2.2

/-- 3. Each branch's map, the second way carrying. -/
def quarterK2 (c : Fin 3) (p : V3) (w : Num4) (j : Fin 32) : M2 :=
  if (qwBranch c j).1 then
    branchMapSecond (fun v => qwMeetSecond c p (qwBranch c j).2.1 v w) (APFOne.TubeForm.vadd p (qwBranch c j).2.2.2.1)
      (APFOne.TubeForm.vadd p (qwBranch c j).2.2.1) (qwBranch c j).2.2.2.2
  else
    branchMap (fun v => qwFourSecond c p (qwBranch c j).2.1 v w) p (APFOne.TubeForm.vadd p (qwBranch c j).2.2.1)
      (qwBranch c j).2.2.2.2

/-- 4. Each branch's next situation. -/
def quarterNext (s : Sit) (j : Fin 32) : Sit :=
  if (qwBranch s.2.1 j).1 then (s.1, s.2.1 + 1, APFOne.TubeForm.vadd s.2.2 (qwBranch s.2.1 j).2.2.1)
  else (!s.1, s.2.1 + 1, s.2.2)

/-- 5. The quarter word's raw instrument at a situation. -/
noncomputable def quarterRaw (s : Sit) : RawInst Sit where
  n := 32
  K := fun j => scale 48 •
    (if s.1 then quarterK1 s.2.1 s.2.2 (readCoin s.2.1 s.2.2) j else quarterK2 s.2.1 s.2.2 (readCoin s.2.1 s.2.2) j)
  next := quarterNext s

/-- 6. The 32 maps at the class place (x, y, 0), from context `c`, as Gaussian matrices. -/
noncomputable def qwKtab (c : Fin 3) (x y : ℤ) : Fin 32 → M2 :=
  if c = 0 then (if x = 0 then (if y = 0 then
      ![!![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩]]
    else
      ![!![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩]])
    else (if y = 0 then
      ![!![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩]]
    else
      ![!![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩]]))
  else if c = 1 then (if x = 0 then (if y = 0 then
      ![!![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩]]
    else
      ![!![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩]])
    else (if y = 0 then
      ![!![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩]]
    else
      ![!![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩]]))
  else (if x = 0 then (if y = 0 then
      ![!![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩]]
    else
      ![!![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩]])
    else (if y = 0 then
      ![!![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩]]
    else
      ![!![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨0, -1⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩],
      !![GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩; GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨1, 0⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, 1⟩; GaussianInt.toComplex ⟨1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨0, -1⟩; GaussianInt.toComplex ⟨-1, 0⟩, GaussianInt.toComplex ⟨0, 0⟩],
      !![GaussianInt.toComplex ⟨0, 0⟩, GaussianInt.toComplex ⟨-1, 0⟩; GaussianInt.toComplex ⟨0, 1⟩, GaussianInt.toComplex ⟨0, 0⟩]]))

/-- 7. A turn about the third axis, with Gaussian whole parts. -/
def Dg (u : GaussianInt) : Matrix (Fin 2) (Fin 2) GaussianInt := !![1, 0; 0, u]

/-- 8. The same table with Gaussian whole entries. -/
def qwGtab (c : Fin 3) (x y : ℤ) : Fin 32 → Matrix (Fin 2) (Fin 2) GaussianInt :=
  if c = 0 then (if x = 0 then (if y = 0 then
      ![!![(⟨1, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, -1⟩, ⟨1, 0⟩],
      !![(⟨1, 0⟩ : GaussianInt), ⟨0, 1⟩; ⟨0, -1⟩, ⟨-1, 0⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨-1, 0⟩; ⟨1, 0⟩, ⟨0, 1⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨1, 0⟩; ⟨1, 0⟩, ⟨0, -1⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨1, 0⟩; ⟨0, 1⟩, ⟨-1, 0⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨-1, 0⟩; ⟨0, 1⟩, ⟨1, 0⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 1⟩; ⟨1, 0⟩, ⟨0, 1⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨1, 0⟩, ⟨0, -1⟩],
      !![(⟨1, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, -1⟩, ⟨1, 0⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, 1⟩, ⟨1, 0⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨-1, 0⟩; ⟨1, 0⟩, ⟨0, 1⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨-1, 0⟩; ⟨-1, 0⟩, ⟨0, 1⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨1, 0⟩; ⟨0, 1⟩, ⟨-1, 0⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨1, 0⟩; ⟨0, -1⟩, ⟨-1, 0⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 1⟩; ⟨1, 0⟩, ⟨0, 1⟩],
      !![(⟨1, 0⟩ : GaussianInt), ⟨0, 1⟩; ⟨-1, 0⟩, ⟨0, 1⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨1, 0⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, -1⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 1⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨-1, 0⟩],
      !![(⟨1, 0⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨-1, 0⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, -1⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨-1, 0⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 1⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨0, 1⟩; ⟨0, 1⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨1, 0⟩; ⟨1, 0⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨-1, 0⟩; ⟨1, 0⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, 1⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, -1⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨1, 0⟩; ⟨1, 0⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, 1⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨-1, 0⟩; ⟨1, 0⟩, ⟨0, 0⟩]]
    else
      ![!![(⟨1, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, -1⟩, ⟨1, 0⟩],
      !![(⟨1, 0⟩ : GaussianInt), ⟨0, 1⟩; ⟨0, -1⟩, ⟨-1, 0⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨-1, 0⟩; ⟨1, 0⟩, ⟨0, 1⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨1, 0⟩; ⟨1, 0⟩, ⟨0, -1⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 1⟩; ⟨-1, 0⟩, ⟨0, -1⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨-1, 0⟩, ⟨0, 1⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨-1, 0⟩; ⟨0, 1⟩, ⟨-1, 0⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨1, 0⟩; ⟨0, 1⟩, ⟨1, 0⟩],
      !![(⟨1, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, -1⟩, ⟨1, 0⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, 1⟩, ⟨1, 0⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨-1, 0⟩; ⟨1, 0⟩, ⟨0, 1⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨-1, 0⟩; ⟨-1, 0⟩, ⟨0, 1⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 1⟩; ⟨-1, 0⟩, ⟨0, -1⟩],
      !![(⟨1, 0⟩ : GaussianInt), ⟨0, 1⟩; ⟨1, 0⟩, ⟨0, -1⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨-1, 0⟩; ⟨0, 1⟩, ⟨-1, 0⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨-1, 0⟩; ⟨0, -1⟩, ⟨-1, 0⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨1, 0⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, -1⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 1⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨-1, 0⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, -1⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨1, 0⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, -1⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨-1, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨0, 1⟩; ⟨0, 1⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨1, 0⟩; ⟨1, 0⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨-1, 0⟩; ⟨1, 0⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, 1⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨1, 0⟩; ⟨1, 0⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨0, 1⟩; ⟨0, 1⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨1, 0⟩; ⟨-1, 0⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, 1⟩, ⟨0, 0⟩]])
    else (if y = 0 then
      ![!![(⟨1, 0⟩ : GaussianInt), ⟨-1, 0⟩; ⟨1, 0⟩, ⟨1, 0⟩],
      !![(⟨1, 0⟩ : GaussianInt), ⟨1, 0⟩; ⟨1, 0⟩, ⟨-1, 0⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨0, 1⟩; ⟨0, 1⟩, ⟨0, 1⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, 1⟩, ⟨0, -1⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨0, -1⟩; ⟨-1, 0⟩, ⟨-1, 0⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨0, 1⟩; ⟨-1, 0⟩, ⟨1, 0⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨1, 0⟩; ⟨0, 1⟩, ⟨0, 1⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨-1, 0⟩; ⟨0, 1⟩, ⟨0, -1⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, -1⟩, ⟨0, 1⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, 1⟩, ⟨0, 1⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨-1, 0⟩; ⟨1, 0⟩, ⟨-1, 0⟩],
      !![(⟨1, 0⟩ : GaussianInt), ⟨-1, 0⟩; ⟨-1, 0⟩, ⟨-1, 0⟩],
      !![(⟨1, 0⟩ : GaussianInt), ⟨1, 0⟩; ⟨0, 1⟩, ⟨0, -1⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨1, 0⟩; ⟨0, -1⟩, ⟨0, -1⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨0, 1⟩; ⟨1, 0⟩, ⟨-1, 0⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨0, 1⟩; ⟨-1, 0⟩, ⟨-1, 0⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, -1⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨-1, 0⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 1⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨-1, 0⟩],
      !![(⟨1, 0⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 1⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨-1, 0⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨-1, 0⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 1⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨0, 1⟩; ⟨1, 0⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨1, 0⟩; ⟨0, -1⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨1, 0⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨1, 0⟩; ⟨0, 1⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨-1, 0⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨1, 0⟩; ⟨0, -1⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨1, 0⟩; ⟨0, 1⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨1, 0⟩, ⟨0, 0⟩]]
    else
      ![!![(⟨1, 0⟩ : GaussianInt), ⟨-1, 0⟩; ⟨1, 0⟩, ⟨1, 0⟩],
      !![(⟨1, 0⟩ : GaussianInt), ⟨1, 0⟩; ⟨1, 0⟩, ⟨-1, 0⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨0, 1⟩; ⟨0, 1⟩, ⟨0, 1⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, 1⟩, ⟨0, -1⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨1, 0⟩; ⟨0, -1⟩, ⟨0, -1⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨-1, 0⟩; ⟨0, -1⟩, ⟨0, 1⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨0, 1⟩; ⟨-1, 0⟩, ⟨-1, 0⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨0, -1⟩; ⟨-1, 0⟩, ⟨1, 0⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, -1⟩, ⟨0, 1⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, 1⟩, ⟨0, 1⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨-1, 0⟩; ⟨1, 0⟩, ⟨-1, 0⟩],
      !![(⟨1, 0⟩ : GaussianInt), ⟨-1, 0⟩; ⟨-1, 0⟩, ⟨-1, 0⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨0, 1⟩; ⟨-1, 0⟩, ⟨1, 0⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨0, 1⟩; ⟨1, 0⟩, ⟨1, 0⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨-1, 0⟩; ⟨0, 1⟩, ⟨0, -1⟩],
      !![(⟨1, 0⟩ : GaussianInt), ⟨-1, 0⟩; ⟨0, -1⟩, ⟨0, -1⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, -1⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨-1, 0⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 1⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨-1, 0⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨-1, 0⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, -1⟩],
      !![(⟨1, 0⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, -1⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨-1, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨0, 1⟩; ⟨1, 0⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨1, 0⟩; ⟨0, -1⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨1, 0⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨1, 0⟩; ⟨0, 1⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨1, 0⟩; ⟨0, -1⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨0, 1⟩; ⟨1, 0⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨0, 1⟩; ⟨-1, 0⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨1, 0⟩; ⟨0, 1⟩, ⟨0, 0⟩]]))
  else if c = 1 then (if x = 0 then (if y = 0 then
      ![!![(⟨1, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, -1⟩, ⟨1, 0⟩],
      !![(⟨1, 0⟩ : GaussianInt), ⟨0, 1⟩; ⟨0, -1⟩, ⟨-1, 0⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨1, 0⟩; ⟨-1, 0⟩, ⟨0, -1⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨-1, 0⟩; ⟨-1, 0⟩, ⟨0, 1⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨-1, 0⟩; ⟨1, 0⟩, ⟨0, 1⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨1, 0⟩; ⟨1, 0⟩, ⟨0, -1⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨-1, 0⟩; ⟨-1, 0⟩, ⟨0, -1⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨1, 0⟩; ⟨-1, 0⟩, ⟨0, 1⟩],
      !![(⟨1, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, -1⟩, ⟨1, 0⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, 1⟩, ⟨1, 0⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨1, 0⟩; ⟨-1, 0⟩, ⟨0, -1⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨1, 0⟩; ⟨1, 0⟩, ⟨0, -1⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨-1, 0⟩; ⟨1, 0⟩, ⟨0, 1⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨-1, 0⟩; ⟨-1, 0⟩, ⟨0, 1⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨-1, 0⟩; ⟨-1, 0⟩, ⟨0, -1⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨-1, 0⟩; ⟨1, 0⟩, ⟨0, -1⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨1, 0⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 1⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, -1⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨-1, 0⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, -1⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨-1, 0⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 1⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨-1, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨0, 1⟩; ⟨0, 1⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨-1, 0⟩; ⟨1, 0⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨1, 0⟩; ⟨1, 0⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, 1⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨1, 0⟩; ⟨1, 0⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, 1⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨-1, 0⟩; ⟨-1, 0⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, 1⟩, ⟨0, 0⟩]]
    else
      ![!![(⟨1, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, -1⟩, ⟨1, 0⟩],
      !![(⟨1, 0⟩ : GaussianInt), ⟨0, 1⟩; ⟨0, -1⟩, ⟨-1, 0⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨1, 0⟩; ⟨-1, 0⟩, ⟨0, -1⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨-1, 0⟩; ⟨-1, 0⟩, ⟨0, 1⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 1⟩; ⟨0, -1⟩, ⟨1, 0⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, -1⟩, ⟨-1, 0⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 1⟩; ⟨0, 1⟩, ⟨-1, 0⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, 1⟩, ⟨1, 0⟩],
      !![(⟨1, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, -1⟩, ⟨1, 0⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, 1⟩, ⟨1, 0⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨1, 0⟩; ⟨-1, 0⟩, ⟨0, -1⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨1, 0⟩; ⟨1, 0⟩, ⟨0, -1⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 1⟩; ⟨0, -1⟩, ⟨1, 0⟩],
      !![(⟨1, 0⟩ : GaussianInt), ⟨0, 1⟩; ⟨0, 1⟩, ⟨1, 0⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 1⟩; ⟨0, 1⟩, ⟨-1, 0⟩],
      !![(⟨1, 0⟩ : GaussianInt), ⟨0, 1⟩; ⟨0, -1⟩, ⟨-1, 0⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨1, 0⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 1⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, -1⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨-1, 0⟩],
      !![(⟨1, 0⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨-1, 0⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 1⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨1, 0⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 1⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨0, 1⟩; ⟨0, 1⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨-1, 0⟩; ⟨1, 0⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨1, 0⟩; ⟨1, 0⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, 1⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, -1⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨-1, 0⟩; ⟨1, 0⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨0, 1⟩; ⟨0, 1⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨-1, 0⟩; ⟨1, 0⟩, ⟨0, 0⟩]])
    else (if y = 0 then
      ![!![(⟨1, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, -1⟩, ⟨1, 0⟩],
      !![(⟨1, 0⟩ : GaussianInt), ⟨0, 1⟩; ⟨0, -1⟩, ⟨-1, 0⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨1, 0⟩; ⟨-1, 0⟩, ⟨0, -1⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨-1, 0⟩; ⟨-1, 0⟩, ⟨0, 1⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨-1, 0⟩; ⟨1, 0⟩, ⟨0, 1⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨1, 0⟩; ⟨1, 0⟩, ⟨0, -1⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨-1, 0⟩; ⟨-1, 0⟩, ⟨0, -1⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨1, 0⟩; ⟨-1, 0⟩, ⟨0, 1⟩],
      !![(⟨1, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, -1⟩, ⟨1, 0⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, 1⟩, ⟨1, 0⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨1, 0⟩; ⟨-1, 0⟩, ⟨0, -1⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨1, 0⟩; ⟨1, 0⟩, ⟨0, -1⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨-1, 0⟩; ⟨1, 0⟩, ⟨0, 1⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨-1, 0⟩; ⟨-1, 0⟩, ⟨0, 1⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨-1, 0⟩; ⟨-1, 0⟩, ⟨0, -1⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨-1, 0⟩; ⟨1, 0⟩, ⟨0, -1⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨1, 0⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 1⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, -1⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨-1, 0⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, -1⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨-1, 0⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 1⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨-1, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨0, 1⟩; ⟨0, 1⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨-1, 0⟩; ⟨1, 0⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨1, 0⟩; ⟨1, 0⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, 1⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨1, 0⟩; ⟨1, 0⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, 1⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨-1, 0⟩; ⟨-1, 0⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, 1⟩, ⟨0, 0⟩]]
    else
      ![!![(⟨0, 1⟩ : GaussianInt), ⟨1, 0⟩; ⟨1, 0⟩, ⟨0, 1⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨-1, 0⟩; ⟨1, 0⟩, ⟨0, -1⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 1⟩; ⟨0, -1⟩, ⟨1, 0⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, -1⟩, ⟨-1, 0⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨-1, 0⟩; ⟨1, 0⟩, ⟨0, 1⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨1, 0⟩; ⟨1, 0⟩, ⟨0, -1⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨-1, 0⟩; ⟨-1, 0⟩, ⟨0, -1⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨1, 0⟩; ⟨-1, 0⟩, ⟨0, 1⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨1, 0⟩; ⟨1, 0⟩, ⟨0, 1⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨1, 0⟩; ⟨-1, 0⟩, ⟨0, 1⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 1⟩; ⟨0, -1⟩, ⟨1, 0⟩],
      !![(⟨1, 0⟩ : GaussianInt), ⟨0, 1⟩; ⟨0, 1⟩, ⟨1, 0⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨-1, 0⟩; ⟨1, 0⟩, ⟨0, 1⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨-1, 0⟩; ⟨-1, 0⟩, ⟨0, 1⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨-1, 0⟩; ⟨-1, 0⟩, ⟨0, -1⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨-1, 0⟩; ⟨1, 0⟩, ⟨0, -1⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 1⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨-1, 0⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨1, 0⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, -1⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, -1⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨-1, 0⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 1⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨-1, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨-1, 0⟩; ⟨-1, 0⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, 1⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨0, 1⟩; ⟨0, 1⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨1, 0⟩; ⟨-1, 0⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨1, 0⟩; ⟨1, 0⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, 1⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨-1, 0⟩; ⟨-1, 0⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, 1⟩, ⟨0, 0⟩]]))
  else (if x = 0 then (if y = 0 then
      ![!![(⟨1, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, -1⟩, ⟨1, 0⟩],
      !![(⟨1, 0⟩ : GaussianInt), ⟨0, 1⟩; ⟨0, -1⟩, ⟨-1, 0⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨1, 0⟩; ⟨-1, 0⟩, ⟨0, -1⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨-1, 0⟩; ⟨-1, 0⟩, ⟨0, 1⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨-1, 0⟩; ⟨0, 1⟩, ⟨-1, 0⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨1, 0⟩; ⟨0, 1⟩, ⟨1, 0⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 1⟩; ⟨-1, 0⟩, ⟨0, -1⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨-1, 0⟩, ⟨0, 1⟩],
      !![(⟨1, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, -1⟩, ⟨1, 0⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, 1⟩, ⟨1, 0⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨1, 0⟩; ⟨-1, 0⟩, ⟨0, -1⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨1, 0⟩; ⟨1, 0⟩, ⟨0, -1⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨-1, 0⟩; ⟨0, 1⟩, ⟨-1, 0⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨-1, 0⟩; ⟨0, -1⟩, ⟨-1, 0⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 1⟩; ⟨-1, 0⟩, ⟨0, -1⟩],
      !![(⟨1, 0⟩ : GaussianInt), ⟨0, 1⟩; ⟨1, 0⟩, ⟨0, -1⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨1, 0⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, -1⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, -1⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨1, 0⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 1⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨-1, 0⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, -1⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨-1, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨0, 1⟩; ⟨0, 1⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨1, 0⟩; ⟨1, 0⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨1, 0⟩; ⟨1, 0⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨0, 1⟩; ⟨0, 1⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨-1, 0⟩; ⟨1, 0⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, 1⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨1, 0⟩; ⟨-1, 0⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, 1⟩, ⟨0, 0⟩]]
    else
      ![!![(⟨1, 0⟩ : GaussianInt), ⟨1, 0⟩; ⟨-1, 0⟩, ⟨1, 0⟩],
      !![(⟨1, 0⟩ : GaussianInt), ⟨-1, 0⟩; ⟨-1, 0⟩, ⟨-1, 0⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨0, 1⟩; ⟨0, 1⟩, ⟨0, -1⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, 1⟩, ⟨0, 1⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨0, -1⟩; ⟨1, 0⟩, ⟨-1, 0⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨0, 1⟩; ⟨1, 0⟩, ⟨1, 0⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨-1, 0⟩; ⟨0, 1⟩, ⟨0, -1⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨1, 0⟩; ⟨0, 1⟩, ⟨0, 1⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, -1⟩, ⟨0, -1⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, 1⟩, ⟨0, -1⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨1, 0⟩; ⟨-1, 0⟩, ⟨-1, 0⟩],
      !![(⟨1, 0⟩ : GaussianInt), ⟨1, 0⟩; ⟨1, 0⟩, ⟨-1, 0⟩],
      !![(⟨1, 0⟩ : GaussianInt), ⟨-1, 0⟩; ⟨0, 1⟩, ⟨0, 1⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨-1, 0⟩; ⟨0, -1⟩, ⟨0, 1⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨0, 1⟩; ⟨-1, 0⟩, ⟨-1, 0⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨0, 1⟩; ⟨1, 0⟩, ⟨-1, 0⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 1⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨1, 0⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨1, 0⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 1⟩],
      !![(⟨1, 0⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 1⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨-1, 0⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, -1⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨-1, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨0, 1⟩; ⟨-1, 0⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨1, 0⟩; ⟨0, 1⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨1, 0⟩; ⟨0, 1⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨0, 1⟩; ⟨-1, 0⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨0, 1⟩; ⟨1, 0⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨-1, 0⟩; ⟨0, 1⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨-1, 0⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨-1, 0⟩; ⟨0, 1⟩, ⟨0, 0⟩]])
    else (if y = 0 then
      ![!![(⟨0, 1⟩ : GaussianInt), ⟨1, 0⟩; ⟨1, 0⟩, ⟨0, 1⟩],
      !![(⟨1, 0⟩ : GaussianInt), ⟨0, 1⟩; ⟨0, -1⟩, ⟨-1, 0⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 1⟩; ⟨0, -1⟩, ⟨1, 0⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨-1, 0⟩; ⟨-1, 0⟩, ⟨0, 1⟩],
      !![(⟨1, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨-1, 0⟩, ⟨0, -1⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨1, 0⟩; ⟨0, 1⟩, ⟨1, 0⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨-1, 0⟩; ⟨0, -1⟩, ⟨1, 0⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨-1, 0⟩, ⟨0, 1⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨1, 0⟩; ⟨1, 0⟩, ⟨0, 1⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, 1⟩, ⟨1, 0⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 1⟩; ⟨0, -1⟩, ⟨1, 0⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨1, 0⟩; ⟨1, 0⟩, ⟨0, -1⟩],
      !![(⟨1, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨-1, 0⟩, ⟨0, -1⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨-1, 0⟩; ⟨0, -1⟩, ⟨-1, 0⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨-1, 0⟩; ⟨0, -1⟩, ⟨1, 0⟩],
      !![(⟨1, 0⟩ : GaussianInt), ⟨0, 1⟩; ⟨1, 0⟩, ⟨0, -1⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨1, 0⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, -1⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, -1⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨1, 0⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 1⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨-1, 0⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, -1⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨-1, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨0, 1⟩; ⟨0, 1⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨1, 0⟩; ⟨1, 0⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨1, 0⟩; ⟨1, 0⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨0, 1⟩; ⟨0, 1⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨-1, 0⟩; ⟨1, 0⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, 1⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨1, 0⟩; ⟨-1, 0⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, 1⟩, ⟨0, 0⟩]]
    else
      ![!![(⟨1, 0⟩ : GaussianInt), ⟨1, 0⟩; ⟨-1, 0⟩, ⟨1, 0⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨0, 1⟩; ⟨0, 1⟩, ⟨0, 1⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨0, 1⟩; ⟨0, 1⟩, ⟨0, -1⟩],
      !![(⟨1, 0⟩ : GaussianInt), ⟨-1, 0⟩; ⟨1, 0⟩, ⟨1, 0⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨0, -1⟩; ⟨1, 0⟩, ⟨-1, 0⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨1, 0⟩; ⟨0, -1⟩, ⟨0, -1⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨-1, 0⟩; ⟨0, 1⟩, ⟨0, -1⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨0, -1⟩; ⟨1, 0⟩, ⟨1, 0⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, -1⟩, ⟨0, -1⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨-1, 0⟩; ⟨1, 0⟩, ⟨-1, 0⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨1, 0⟩; ⟨-1, 0⟩, ⟨-1, 0⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, -1⟩, ⟨0, 1⟩],
      !![(⟨1, 0⟩ : GaussianInt), ⟨-1, 0⟩; ⟨0, 1⟩, ⟨0, 1⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨0, 1⟩; ⟨-1, 0⟩, ⟨1, 0⟩],
      !![(⟨0, -1⟩ : GaussianInt), ⟨0, 1⟩; ⟨-1, 0⟩, ⟨-1, 0⟩],
      !![(⟨1, 0⟩ : GaussianInt), ⟨1, 0⟩; ⟨0, -1⟩, ⟨0, 1⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 1⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨1, 0⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨1, 0⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 1⟩],
      !![(⟨1, 0⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 1⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨-1, 0⟩],
      !![(⟨-1, 0⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, -1⟩],
      !![(⟨0, 1⟩ : GaussianInt), ⟨0, 0⟩; ⟨0, 0⟩, ⟨-1, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨0, 1⟩; ⟨-1, 0⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨1, 0⟩; ⟨0, 1⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨1, 0⟩; ⟨0, 1⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨0, 1⟩; ⟨-1, 0⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨0, 1⟩; ⟨1, 0⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨-1, 0⟩; ⟨0, 1⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨-1, 0⟩, ⟨0, 0⟩],
      !![(⟨0, 0⟩ : GaussianInt), ⟨-1, 0⟩; ⟨0, 1⟩, ⟨0, 0⟩]]))

/-- 9. The successes' common quarter turn, twice over, at each class place. -/
def qwRg (c : Fin 3) (x y : ℤ) : Matrix (Fin 2) (Fin 2) GaussianInt :=
  if c = 0 then (if x = 0 then (if y = 0 then
      !![(⟨1, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, -1⟩, ⟨1, 0⟩]
    else
      !![(⟨1, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, -1⟩, ⟨1, 0⟩])
    else (if y = 0 then
      !![(⟨1, 0⟩ : GaussianInt), ⟨-1, 0⟩; ⟨1, 0⟩, ⟨1, 0⟩]
    else
      !![(⟨1, 0⟩ : GaussianInt), ⟨-1, 0⟩; ⟨1, 0⟩, ⟨1, 0⟩]))
  else if c = 1 then (if x = 0 then (if y = 0 then
      !![(⟨1, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, -1⟩, ⟨1, 0⟩]
    else
      !![(⟨1, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, -1⟩, ⟨1, 0⟩])
    else (if y = 0 then
      !![(⟨1, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, -1⟩, ⟨1, 0⟩]
    else
      !![(⟨0, 1⟩ : GaussianInt), ⟨1, 0⟩; ⟨1, 0⟩, ⟨0, 1⟩]))
  else (if x = 0 then (if y = 0 then
      !![(⟨1, 0⟩ : GaussianInt), ⟨0, -1⟩; ⟨0, -1⟩, ⟨1, 0⟩]
    else
      !![(⟨1, 0⟩ : GaussianInt), ⟨1, 0⟩; ⟨-1, 0⟩, ⟨1, 0⟩])
    else (if y = 0 then
      !![(⟨0, 1⟩ : GaussianInt), ⟨1, 0⟩; ⟨1, 0⟩, ⟨0, 1⟩]
    else
      !![(⟨1, 0⟩ : GaussianInt), ⟨1, 0⟩; ⟨-1, 0⟩, ⟨1, 0⟩]))

/-- 10. Each success's unit, its turn before, and its sign after, at each class place. -/
def qwKap (c : Fin 3) (x y : ℤ) : Fin 16 → GaussianInt :=
  if c = 0 then (if x = 0 then (if y = 0 then
      ![(⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt)]
    else
      ![(⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt)])
    else (if y = 0 then
      ![(⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt)]
    else
      ![(⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt)]))
  else if c = 1 then (if x = 0 then (if y = 0 then
      ![(⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt)]
    else
      ![(⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt)])
    else (if y = 0 then
      ![(⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt)]
    else
      ![(⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt)]))
  else (if x = 0 then (if y = 0 then
      ![(⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt)]
    else
      ![(⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt)])
    else (if y = 0 then
      ![(⟨1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt)]
    else
      ![(⟨1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt)]))

def qwAlp (c : Fin 3) (x y : ℤ) : Fin 16 → GaussianInt :=
  if c = 0 then (if x = 0 then (if y = 0 then
      ![(⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt)]
    else
      ![(⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt)])
    else (if y = 0 then
      ![(⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt)]
    else
      ![(⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt)]))
  else if c = 1 then (if x = 0 then (if y = 0 then
      ![(⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt)]
    else
      ![(⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt)])
    else (if y = 0 then
      ![(⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt)]
    else
      ![(⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt)]))
  else (if x = 0 then (if y = 0 then
      ![(⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt)]
    else
      ![(⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt)])
    else (if y = 0 then
      ![(⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt)]
    else
      ![(⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, -1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt), (⟨0, 1⟩ : GaussianInt)]))

def qwBet (c : Fin 3) (x y : ℤ) : Fin 16 → GaussianInt :=
  if c = 0 then (if x = 0 then (if y = 0 then
      ![(⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt)]
    else
      ![(⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt)])
    else (if y = 0 then
      ![(⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt)]
    else
      ![(⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt)]))
  else if c = 1 then (if x = 0 then (if y = 0 then
      ![(⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt)]
    else
      ![(⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt)])
    else (if y = 0 then
      ![(⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt)]
    else
      ![(⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt)]))
  else (if x = 0 then (if y = 0 then
      ![(⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt)]
    else
      ![(⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt)])
    else (if y = 0 then
      ![(⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt)]
    else
      ![(⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt), (⟨-1, 0⟩ : GaussianInt), (⟨1, 0⟩ : GaussianInt)]))

end APFOne.QuarterRaw
