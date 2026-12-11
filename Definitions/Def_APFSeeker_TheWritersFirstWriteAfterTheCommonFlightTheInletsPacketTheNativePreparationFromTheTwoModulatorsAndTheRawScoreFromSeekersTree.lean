/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 341, 2026-12-02; not gated, not reviewed)
name: APFSeeker_TheWritersFirstWriteAfterTheCommonFlightTheInletsPacketTheNativePreparationFromTheTwoModulatorsAndTheRawScoreFromSeekersTree
title: The writer's first write after the common flight, the inlet's packet, the native preparation from the two
 modulators, and the raw score: Seeker's definitions, carried from Seeker's tree into the ledger's
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-12-02 13:15 Pacific, to this seat: "go on L8 - we will eventually derive
 the call on 2". Sib's links page, version 5, L8: "Would close it. Seeker's modules brought to ledger form and the
 links built in the ledger tree." Seeker's modules, as built here at pass 334 (MANIFEST of 113) and today
 (MANIFEST of 55): TurnWriter, TicksBeforePair, LocalInlet, FirstPairRecord, RelativeRecombination, RelativeRead,
 RelativeStageCheck, CoherentCarrier, NativePreparation, IndependentPackets and RawWriteScore. Only the
 declarations that the link of pass 334 (WriterShareRead) reaches are carried, found by a walk of the constants.
status: SUPPLIED. Definitions only, and one lemma (carrier_weight) that a definition's proof uses. Each is Seeker's,
 carried with its text unchanged but for three things: each namespace APFOne.X is renamed APFOne.Seeker.X, so that
 no name here clashes with Seeker's own tree; three helpers Seeker made private are made public, so that the
 theorem file can use them; and the opens of names not carried are dropped.
statement: the definitions, by Seeker's namespaces.
 TurnWriter: knock, the coupled step at gTwo; writer p, the pair's making at place p on the side opposed.
 TicksBeforePair: site, low, high, three places of the grid.
 LoadedInlet: fly, three records of the rule for the second way; blank, a state of gTwo with no grid record.
 FirstPairRecord: rawJoint, start. RelativeRecombination: represented, the two modulators read as Held2.
 RelativeRead: Outputs, outs, a modulator's two outputs. Sib263Comparison: signMarks, signStart, equalSumWeight.
 SibCoherentCarrier: joint, vector, plus, signMarks, control, the two controls.
 NativePreparation: carrierJoint, carrier_weight, pureJoint, ofModulators, equalSum, original, the mixture of
 joints that the two modulators of a state of gTwo prepare.
 IndependentInlet: lowB, highB, rowPackets, Amp, amplitude, fromFirst, fromSecond, emit, landed, fraction, packet,
 the inlet's packet from the two modulators' outputs.
 RawWriteScore: score, the raw field's weight at the writer's site over sixteen.
note: These are Seeker's choices, not derived: the embedding of the two modulators on the first two corners, the
 packet, the flight and the score. Carrying them does not say they are forced. No lane. No claim that the transfer
 is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of
 their clauses, is discharged.
-/
import Definitions.Def_APFMark_TheModulatorsTwoOutputsReadAsSigns
import Definitions.Def_APFMark_TheWorldOfMarksWithAnythingInside
import Definitions.Def_APFMark_TheWorldOfMarksWithWordsOfWiresAndReadings
import Definitions.Def_APFMark_TheWorldOfSeveralPlaces
import Definitions.Def_APFMark_TwoModulatorsInOneContext
import Definitions.Def_APFMark_TwoModulatorsReadAsTheNumberOfAPlaceOfTheGridWorld
import Definitions.Def_APFMark_WiresAndTheFeedBackInTheWorldOfMarksWithAnythingInside
import Definitions.Def_APFOne_TheGridWorldWithTheTieAndTheWorldOfMarksInWordFormJoinedAsOneWorld
import Definitions.Def_APFOne_TheOccupantWhereTheCoupledStepLives
import Definitions.Def_APFOne_ThePlacesParityTreesWhoseMeetingsAreAtOnePlaceAProductAcrossASplitOfTheNumbersAndTheCNOTWitness
import Definitions.Def_APFOne_TheQuarterWordsRawInstrumentAtEverySituationItsBranchesTheirMapsTheirNextSituationsAndTheMapsAtTheClassPlaces
import Definitions.Def_APFPaper5_K3_TwoComponents
import Definitions.Def_APFPaper6_LongWaves3
import Definitions.Def_APFPaper6_MarkAndMaking
import Definitions.Def_APFPaper6_MarksOnTheGrid
import Definitions.Def_APFPaper6_PairsOfWays3
import Definitions.Def_APFPaper6_TheMarkOfThePair
import Definitions.Def_APFPaper6_TheTieAsAWord
import Definitions.Def_APFPaper6_TurnRule3
import Definitions.Def_APFPaper6_TwoWaysAtAPlace
import Definitions.Def_APFPaper6_TwoWaysOnTheGrid
import Definitions.Def_APFSib_TheFragmentInstrumentsOnTheCarriersNumberSteeredTreesOfThemTheirEffectsAndTheSetsOfEffectsAtEachSituation
import Definitions.Def_APFSib_TheJointAtAPlaceAsFourComplexNumbersAndTheMatricesOfWhatActsOnIt
import Definitions.Def_APFSib_TheJointFragmentOfTheWorldOfTwoCarriersAndTwoHelpersTreesOnTheJointWithLeavesReadYesOrLabelledTheirMatricesAndTheWorldsWeight
import Definitions.Def_APFSib_TheMeetingRuleOfOnePlaceAndOneContextTriesOfTheCZResourceTreeRetriedWhereTheHelpersDoNotComeHomeAndThePartsAndWeightsAlongOneAndCZ
import Definitions.Def_APFSib_TheOneWorldsCleanGadgetAndXReadingAtEverySituationThePartnersCoinThereFromTheWorldsOwnWordsMovedFromItsClassAndTheScales
import Definitions.Def_APFSib_TheOneWorldsRawInstrumentsTheBranchMapFromTheWorldsRunsTheCleanGadgetAndTheXReadingAtAPlaceWithAPartnerHeldThere
import Definitions.Def_APFSib_TheOneWorldsWeakGadgetAtEverySituationThePartnerHeldRawInAnUnbalancedCoinFromTheWorldsOwnWordsWithWeightsOneToTwo
import Definitions.Def_APFSib_TwoWaysAtAPlaceAsPaper5sJointFragmentMixturesOfJointsHeldThereAndPairsOfWordsReadAtEveryPairOfPlacesAndSides
import Definitions.Def_APFTarget_TheFarEndPaper5sSoundFragmentAndItsFourSaturationConditionsAsNamedFurtherKs
import Definitions.Def_LawsOfForm_Arithmetic

set_option autoImplicit false

namespace APFOne.Seeker.TurnWriter

open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFMark.Inside (twoModulators)

abbrev knock : Fr gTwo gTwo := .knockBoth (0,0)

def writer (p : V3) : Fr gTwo gTwo := .grid _ (.mkPair (0,0) p false)

end APFOne.Seeker.TurnWriter

namespace APFOne.Seeker.TicksBeforePair

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFMark.Inside (twoModulators)
open APFOne.Seeker.TurnWriter

def site : V3 := ⟨0,0,0⟩

def low : V3 := ⟨-1,-1,-1⟩

def high : V3 := ⟨1,1,1⟩

end APFOne.Seeker.TicksBeforePair

namespace APFOne.Seeker.LoadedInlet

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.Seeker.TurnWriter
open APFOne.Seeker.TicksBeforePair (site low high)
open APFMark.Inside (twoModulators)

def fly (F : JField) : JField := tickSecond 0 (tickSecond 2 (tickSecond 1 F))

def blank (marks : APFMark.Words.St twoModulators) (F : JField) : St gTwo :=
  ((fun _ => false,F),marks)

end APFOne.Seeker.LoadedInlet

namespace APFOne.Seeker.FirstPairRecord

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFMark.Inside (twoModulators)
open APFOne.Seeker.TurnWriter

/-- A product of two independently specified one-way numbers. Reversing the
two discarded entries leaves the two retained entries fixed. -/
def rawJoint (flip : Bool) : TwoWays.Joint2 :=
  if flip then TwoWays.pairOf ⟨1,0,1,0⟩ ⟨-1,0,1,0⟩
  else TwoWays.pairOf ⟨1,0,-1,0⟩ ⟨1,0,1,0⟩

/-- The grid record book is empty and the only occupied cell holds the product.
The two spectator modulators can carry any original preparation. -/
def start (p : V3) (flip : Bool) (marks : APFMark.Words.St twoModulators) : St gTwo :=
  ((fun _ => false, onlyAtJ p p (rawJoint flip)), marks)

end APFOne.Seeker.FirstPairRecord

namespace APFOne.Seeker.RelativeRecombination

open APFPaper1.Continuation APFPaper6.TurnRule3 APFMark.Inside LawsOfForm

def represented (x : St gTwo) := twoAsHeld (firstOf x.2) (secondOf x.2)

end APFOne.Seeker.RelativeRecombination

namespace APFOne.Seeker.RelativeRead

open APFPaper1.Continuation APFPaper6.TurnRule3 APFMark.Inside LawsOfForm APFOne.Seeker.TurnWriter
open APFOne.Seeker.RelativeRecombination (represented)

abbrev Outputs := Bool × Bool

def outs (s : APFMark.Inside.St modulator) : Outputs := ((readsCell s).2 3,(readsCell s).2 7)

end APFOne.Seeker.RelativeRead

namespace APFOne.Seeker.Sib263Comparison

open APFPaper1.Continuation APFMark.Inside LawsOfForm
open APFOne.Seeker.TurnWriter APFOne.Seeker.RelativeRecombination APFPaper5.K3
open APFOne.Seeker.TicksBeforePair (site)

def signMarks (turned : Bool) : APFMark.Words.St twoModulators :=
  (fun _ => LawsOfForm.Form.blank, fun j =>
    if j.val = 0 ∨ j.val = 9 ∨ (turned = true ∧ j.val = 13)
    then LawsOfForm.marked else LawsOfForm.Form.blank)

def signStart (turned : Bool) : St gTwo :=
  FirstPairRecord.start site false (signMarks turned)

/-- Algebraic response to the equal-sum projector if the two held components
are embedded coherently. The two controls each have squared norm four.
The factor eight accounts for that norm and the projector's factor of two. -/
noncomputable def equalSumWeight (h : Held2) : ℝ :=
  ((h.a1 + h.b1)^2 + (h.a2 + h.b2)^2) / 8

end APFOne.Seeker.Sib263Comparison

namespace APFOne.Seeker.SibCoherentCarrier

open APFPaper1.Continuation APFMark.Inside LawsOfForm APFOne.Seeker.TurnWriter
open APFOne.Seeker.RelativeRecombination APFPaper5.K3
open APFOne.Seeker.TicksBeforePair (site)
open APFPaper6.TurnRule3 APFPaper6.TwoWays APFSib.Place Matrix

/-- Both outputs of each original modulator enter the existing integer encoding
on the first way. The other way is chosen blank. This constructs a carrier
state; it makes no assertion about the grid field's actual incoming value. -/
def joint (x : St gTwo) : Joint2 :=
  (numOfTwo (firstOf x.2) (secondOf x.2), ⟨0,0,0,0⟩)

/-- The complex amplitudes of the two held components in the first two corners. -/
def vector (h : Held2) : Ix → ℂ :=
  fun i => if i.1 = 0 then
    if i.2 = 0 then ⟨h.a1,h.a2⟩ else ⟨h.b1,h.b2⟩
  else 0

/-- The equal-sum projector on the first way. -/
noncomputable def plus : Matrix Ix Ix ℂ :=
  fun i j => if i.1 = 0 ∧ j.1 = 0 then (2:ℂ)⁻¹ else 0

def signMarks (turned : Bool) : APFMark.Words.St twoModulators :=
  (fun _ => LawsOfForm.Form.blank, fun j =>
    if j.val = 0 ∨ j.val = 9 ∨ (turned = true ∧ j.val = 13)
    then LawsOfForm.marked else LawsOfForm.Form.blank)

def control (turned : Bool) : St gTwo :=
  FirstPairRecord.start site false (signMarks turned)

end APFOne.Seeker.SibCoherentCarrier

namespace APFOne.Seeker.NativePreparation

open APFMark.Inside
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TurnRule3 (weight)
open APFSib.JointBridge APFSib.JointFrag APFSib.Fragment
open APFPaper1.Continuation APFOne.Seeker.TurnWriter

/-- Embed the existing two-modulator reading on the first two carrier corners. -/
def carrierJoint (a b : APFMark.Inside.St modulator) : Joint2 :=
  (numOfTwo a b, ⟨0, 0, 0, 0⟩)

theorem carrier_weight (a b : APFMark.Inside.St modulator) : jweight (carrierJoint a b) = 4 := by
  have one (v : Bool) : signZ v ^ 2 = 1 := by cases v <;> norm_num [signZ]
  simp [jweight, carrierJoint, numOfTwo, weight, one]

/-- One joint with unit rational preparation weight. -/
def pureJoint (j : Joint2) (hj : jweight j ≠ 0) : JMix :=
  ⟨1, ⟨fun _ => (1, j), ⟨fun _ => ⟨by change (0 : ℚ) ≤ 1; norm_num, hj⟩, by simp⟩⟩⟩

def ofModulators (a b : APFMark.Inside.St modulator) : JMix :=
  pureJoint (carrierJoint a b) (by rw [carrier_weight]; decide)

/-- The real quadratic weight of the equal-sum carrier projector, from the native density. -/
noncomputable def equalSum (s : JMix) : ℝ :=
  let p := corners (0,0)
  let q := corners (0,1)
  ((rhoJ s p p + rhoJ s p q + rhoJ s q p + rhoJ s q q).re) / 2

/-- The existing B06 word's two modulators as an input to Sib's native fragment. -/
def original (x : APFOne.St gTwo) : JMix := ofModulators (firstOf x.2) (secondOf x.2)

end APFOne.Seeker.NativePreparation

namespace APFOne.Seeker.IndependentInlet

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFMark.Inside APFOne.Seeker.TurnWriter APFOne.Seeker.RelativeRecombination
open APFOne.Seeker.TicksBeforePair (site low high)

def lowB : V3 := ⟨-1,1,-1⟩

def highB : V3 := ⟨1,-1,1⟩

/-- The low/high packets see only the first source. The other two sites see
only the second source, with fixed signs and quarter turns set by the flight. -/
def rowPackets (n m : Num4) (q : V3) : Num4 :=
  if q = low then ⟨n.r,n.x,0,0⟩ else
  if q = high then ⟨-n.y,-n.z,0,0⟩ else
  if q = lowB then ⟨m.x,-m.r,0,0⟩ else
  if q = highB then ⟨-m.z,m.y,0,0⟩ else ⟨0,0,0,0⟩

abbrev Amp := ℤ × ℤ

def amplitude (s : APFMark.Inside.St modulator) : Amp :=
  (signZ ((readsCell s).2 3),signZ ((readsCell s).2 7))

def fromFirst (a : Amp) : TwoWays.Joint2 :=
  (⟨a.1,a.2,a.1,a.2⟩,⟨-a.1,-a.2,a.1,a.2⟩)

def fromSecond (b : Amp) : TwoWays.Joint2 :=
  (⟨-b.1,-b.2,b.1,b.2⟩,⟨-b.1,-b.2,-b.1,-b.2⟩)

def emit (a b : Amp) : JField := fun p q =>
  if p = site then
    (rowPackets (fromFirst a).1 (fromSecond b).1 q,rowPackets (fromFirst a).2 (fromSecond b).2 q)
  else zeroJ

def landed (a b : Amp) := TwoWays.jadd (fromFirst a) (fromSecond b)

noncomputable def fraction (j : TwoWays.Joint2) : ℝ :=
    (APFSib.JointBridge.jweight (gainPair false j) : ℝ) / (APFSib.JointBridge.jweight j : ℝ)

def packet (x : St gTwo) := emit (amplitude (firstOf x.2)) (amplitude (secondOf x.2))

end APFOne.Seeker.IndependentInlet

namespace APFOne.Seeker.RawWriteScore

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFMark.Inside APFOne.Seeker.TurnWriter
open APFOne.Seeker.TicksBeforePair (site)
open APFOne.Seeker.IndependentInlet APFSib.JointBridge

/-- A real-valued function of the raw field left at the writer's own site. -/
noncomputable def score (y : St gTwo) : ℝ :=
  (jweight (y.1.2 site site) : ℝ) / 16

end APFOne.Seeker.RawWriteScore
