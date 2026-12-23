/-
name: APFSeeker_TheWordsOfTrial094AndTheEmissionOf096ThatTheTwoEmissionFilesUse
title: The words of trial 094 and the emission of 096 that the two emission files use
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Seeker (354), Closet branch seeker/354-intake-20261221, 21 December 2026, the spans of his trials 084, 091, 093, 094 and 156
 that Void's two files use; research, carried under record 196. Definitions are placed apart from theorems; a definition's "private"
 is dropped for that; one definition already in the tree (portCell) is imported and not repeated. No statement is changed.
status: definitions only.
statement: in words.
 1. The relative read and its probe. 2. once84, nineWord91, nineState91, packet93, launch93, referenceGrid93: words and fields of
    trials 084, 091 and 093. 3. tap94, chart94, start94, before94, full94, returnWord94, path94, branch94, policy94: trial 094.
 4. portVector: the opposed parts at a port.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFB06_PhysicalDomain
import Definitions.Def_APFSeeker_TheSupportAndFullReturnOfTheNamedKnock
import Definitions.Def_APFMark_TheWorldOfMarksWithAnythingInside
import Definitions.Def_APFMark_TheWorldOfMarksWithWordsOfWiresAndReadings
import Definitions.Def_APFMark_TheWorldOfSeveralPlaces
import Definitions.Def_APFMark_TheWorldWithAList
import Definitions.Def_APFMark_TwoModulatorsInOneContext
import Definitions.Def_APFMark_WiresAndTheFeedBackInTheWorldOfMarksWithAnythingInside
import Definitions.Def_APFOccupant_TheFourHeldStatesOfASideAndRingAndTwoBooleanTestsForTheFiniteCheckThatFindsThem
import Definitions.Def_APFOne_TheDistinctionsOfTheOneWorld
import Definitions.Def_APFOne_TheGridWorldWithTheTieAndTheWorldOfMarksInWordFormJoinedAsOneWorld
import Definitions.Def_APFOne_TheOccupantWhereTheCoupledStepLives
import Definitions.Def_APFOne_TheSourceDataOfTheOneWorld
import Definitions.Def_APFPaper1_ContinuationWords
import Definitions.Def_APFPaper6_PairsOfWays3
import Definitions.Def_APFPaper6_TheMarkOfThePair
import Definitions.Def_APFPaper6_TheTieAsAWord
import Definitions.Def_APFPaper6_TurnRule3
import Definitions.Def_APFPaper6_TwoWaysAtAPlace
import Definitions.Def_APFPaper6_TwoWaysOnTheGrid
import Definitions.Def_APFSeeker_SharedWordsFromCheckBodies
import Definitions.Def_APFSeeker_SharedWordsFromContactGate
import Definitions.Def_APFSeeker_SharedWordsFromCornerScalar
import Definitions.Def_APFSeeker_SharedWordsFromCouplingPlate
import Definitions.Def_APFSeeker_SharedWordsFromDispatchContact
import Definitions.Def_APFSeeker_SharedWordsFromDispatchGuard
import Definitions.Def_APFSeeker_SharedWordsFromFirstPairRecord
import Definitions.Def_APFSeeker_SharedWordsFromFlight91
import Definitions.Def_APFSeeker_SharedWordsFromHeld94
import Definitions.Def_APFSeeker_SharedWordsFromLocalInlet
import Definitions.Def_APFSeeker_SharedWordsFromMissingMate
import Definitions.Def_APFSeeker_SharedWordsFromModes93
import Definitions.Def_APFSeeker_SharedWordsFromOriginalFlights
import Definitions.Def_APFSeeker_SharedWordsFromPhase93
import Definitions.Def_APFSeeker_SharedWordsFromPorts93
import Definitions.Def_APFSeeker_SharedWordsFromPrice86
import Definitions.Def_APFSeeker_SharedWordsFromRelativeProbe
import Definitions.Def_APFSeeker_SharedWordsFromRetarget
import Definitions.Def_APFSeeker_SharedWordsFromReturn91
import Definitions.Def_APFSeeker_SharedWordsFromReturnCycle
import Definitions.Def_APFSeeker_SharedWordsFromReturnLive
import Definitions.Def_APFSeeker_SharedWordsFromSame83
import Definitions.Def_APFSeeker_SharedWordsFromServingMotion
import Definitions.Def_APFSeeker_SharedWordsFromSumReading508
import Definitions.Def_APFSeeker_SharedWordsFromThrough73
import Definitions.Def_APFSeeker_SharedWordsFromTicksBeforePair
import Definitions.Def_APFSeeker_SharedWordsFromTurnWriter
import Definitions.Def_APFSeeker_SharedWordsFromWriterBoundary
import Definitions.Def_APFSeeker_TheWordsOfTheCompact097Certificate
import Definitions.Def_APFSeeker_TrialNineOneTheHomeAndReturnWordsAndTheWordsTheirProofsUse
import Definitions.Def_APF_B01_DeclaredInput
import Definitions.Def_APF_B06_DeclaredInput
import Definitions.Def_LawsOfForm_Algebra
import Definitions.Def_LawsOfForm_Arithmetic
import Theorems.Thm_APFMark_the_feed_back_of_a_mark_into_the_cell_inside_it_is_the_wave_unheld_the_side_turns_over_at_every_step_and_held_by_its_record_the_side_stays_while_the_wave_runs_on_unseen
import Theorems.Thm_APFMark_two_modulators_in_one_context_each_places_part_runs_as_the_one_modulator_context_the_two_knocks_commute_and_the_carriers_records_see_only_the_difference_of_the_two_counts
import Theorems.Thm_APFSeeker_the_compact_097_certificate_held_two_member_families_on_the_canonical_domain_their_retained_finish_and_the_two_family_ends
import Theorems.Thm_APFSeeker_trial_091_six_ticks_at_no_added_address_the_home_reading_that_opens_the_writer_the_named_return_and_the_suppliers_they_use

set_option autoImplicit false

section

open APFPaper1.Continuation APFPaper6.TurnRule3 APFMark.Inside LawsOfForm APFOne.TurnWriter

namespace APFOne.RelativeRead

def outs (s : APFMark.Inside.St modulator) : Outputs := ((readsCell s).2 3,(readsCell s).2 7)

def compareBits (a b : Outputs) : Outputs :=
  if a.1 == a.2 then (a.1 == b.1,a.1 == b.2) else (a.2 == b.2,a.1 == b.1)

def code (s : St gTwo) := compareBits (outs (firstOf s.2)) (outs (secondOf s.2))

def reportWire : Wire twoModulators.dims :=
  (fun i => if i.val = 0 then hiExpr else loExpr,
   fun j => if j.val = 0 ∨ j.val = 9 then .cross .blank else .var (2+j.val))

abbrev wired (w : Wire twoModulators.dims) : Fr gTwo gTwo := .marks (0,0) (.wire twoModulators w)

def report (s : St gTwo) := act (wired reportWire) s

def reported (s : St gTwo) : Outputs := ((dMarksTwo 0).val s,(dMarksTwo 1).val s)

def andB (a b : Bool) := !((!a)||(!b))

def eqB (a b : Bool) := (andB a b)||(andB (!a) (!b))

def selB (c a b : Bool) := (andB c a)||(andB (!c) b)

end APFOne.RelativeRead

end

section

open APFPaper1.Continuation APFPaper6.TurnRule3 APFMark.Inside LawsOfForm APFOne.TurnWriter

namespace APFOne.RelativeRead

abbrev checkOwn (i : Fin 2) : Fr gTwo gTwo := .marks (0,0) (.read twoModulators i)

def tested (want : Outputs) (s : St gTwo) := act (writer want) s

def probe (want : Outputs) : Word Fr gTwo gTwo :=
  .cons (writer want) (.cons (checkOwn 0) (.single (checkOwn 1)))

def queryServe (p : V3) (want : Outputs) := (probe want).append (pKeepTwo p).val.2

end APFOne.RelativeRead

end

section

open APFPaper1.Continuation APFOne APFOne.OccupiedFlight APFMark.Inside

open Seeker.Dispatch (Room keys)

namespace Seeker.Load084

def once84 : Seeker.Interact072.Word72 := .single (.marks (0,0) (.wire twoModulators knockSecondWire))

end Seeker.Load084

end

section

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3

open APFOne APFOne.TurnWriter APFOne.OccupiedFlight

open Seeker.RingTest Seeker.Settled

open Seeker.Origin

open Seeker.After

open Seeker.Return

open Seeker.Dispatch

open Seeker.Coupling

open Seeker.Derivation

open APFClosedWorld.Occupant

open Seeker.FieldNetwork

open APFBridge

open Seeker.ClosureTest APFOne.TubeForm Seeker.Tube038 Seeker.Fixed039

open Seeker.Interact072

open Seeker.Joint082

open Seeker.Pair083

open Seeker.Load084

open Seeker.Source085

open Seeker.Price086

open APFOccupant.AnyRings

open APFOriented

open Seeker.Domain089 APFMark.Inside LawsOfForm

open APFOriented

open Seeker.Domain089

namespace Seeker.Lineage091

def nineWord91 : Word72 := flightWord91.append nextSix91

end Seeker.Lineage091

end

section

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3

open APFPaper6.TwoWays (singlet)

open APFPaper6.TwoWaysGrid (JField onlyAtJ)

open APFOne APFOne.TurnWriter APFOne.OccupiedFlight

open APFOne.TicksBeforePair (site)

open APFOne.CornerScalar (field)

open APFOne.WriterBoundary (addField)

open Seeker.Lineage091 Seeker.Lineage092 Seeker.Dispatch Seeker.Coupling

open Seeker.Contact (Memory)

namespace Seeker.Ports093

def packet93 (r : Bool) (a : GaussianInt) : JField :=
  field (a.re,a.im) (onlyAtJ site (port93 r) singlet)

def source93 (a b : GaussianInt) : JField := addField (packet93 false a) (packet93 true b)

def launch93 (m : Memory) (a b : GaussianInt) : Room := ((fun _ => false,source93 a b),m)

end Seeker.Ports093

end

section

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3

open APFPaper6.TwoWaysGrid (JField)

open APFOne APFOne.TurnWriter APFOne.OccupiedFlight

open APFOne.WriterBoundary (addField)

open Seeker.Dispatch Seeker.Coupling Seeker.Derivation Seeker.Pair083 Seeker.Price086

open Seeker.Lineage091 Seeker.Lineage092 Seeker.Domain089

open Seeker.Ports093

namespace Seeker.Reference093

def referenceGrid93 (a b : GaussianInt) : JField :=
  addField (Seeker.Coupling.source false) (source93 a b)

end Seeker.Reference093

end

section

open LawsOfForm APFPaper1.Continuation APFPaper6 APFOne APFOne.TurnWriter APFOne.OccupiedFlight

open APFMark.Inside APFOccupant.AnyRings APFOccupant.HeldRing APFOccupant.Sum508

open Seeker.Contact (Memory)

open Seeker.Families090 Seeker.Domain089 Seeker.Ports093

namespace Seeker.Held094

def ring94 (b : Bool) : RingState := if b then H4 else H3

def chart94 (l r : Bool) : Memory := memory94 (ring94 l) (ring94 r)

end Seeker.Held094

end

section

open APFPaper6 APFPaper6.TurnRule3

open APFPaper6.TwoWays (Joint2)

open APFPaper6.TwoWaysGrid (JField zeroJ)

open APFOne.TicksBeforePair (site)

open APFOne.WriterBoundary (addField)

open Seeker.Reference093 Seeker.Ports093

namespace Seeker.Handoff094

def unit94 : GaussianInt := ⟨1,1⟩

def upstream94 (p q : V3) : Joint2 :=
  if p ≠ site then zeroJ
  else if q = ⟨1,-1,-1⟩ ∨ q = ⟨1,-1,3⟩ then (⟨-1,-1,0,0⟩,⟨0,0,0,0⟩)
  else if q = ⟨-1,-3,-3⟩ ∨ q = ⟨-1,-3,1⟩ then (⟨0,0,0,0⟩,⟨-1,-1,0,0⟩)
  else if q = ⟨3,3,3⟩ then (⟨2,-2,0,0⟩,⟨0,0,0,0⟩)
  else if q = ⟨-3,-3,-3⟩ then (⟨0,0,0,0⟩,⟨-2,2,0,0⟩)
  else zeroJ

def fixed94 : JField := addField (referenceGrid93 unit94 (-unit94)) upstream94

end Seeker.Handoff094

end

section

open LawsOfForm APFPaper1.Continuation APFPaper6 APFOne APFOne.TurnWriter APFOne.OccupiedFlight

open APFMark.Inside

open Seeker.Dispatch (Room keys)

namespace Seeker.Held094

def tapWire94 := APFMark.Words.bringIn twoModulators 12

def tapFrag94 : Fr gTwo gTwo := .marks (0,0) (.wire twoModulators tapWire94)

def tap94 : Word Fr gTwo gTwo := Word.single tapFrag94

def seen94 (G : TiedGrid.St) (late : Bool) : Room := act tapFrag94 (G,chart94 false (!late))

def resetFrag94 : Fr gTwo gTwo := .marks (0,0) (.wire twoModulators resetWire94)

end Seeker.Held094

end

section

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3

open APFOne APFOne.TurnWriter APFOne.OccupiedFlight

open APFOne.TicksBeforePair (site)

open APFOccupant.AnyRings APFOccupant.Sum508

open Seeker.Derivation Seeker.Dispatch Seeker.Coupling Seeker.Lineage091 Seeker.Lineage092

open Seeker.Ports093 Seeker.Held094 Seeker.Return Seeker.Domain089

namespace Seeker.Handoff094

def start94 (late : Bool) : Room := ((fun _ => false,fixed94),chart94 false (!late))

def before94 (d : Bool) : Word Fr gTwo gTwo :=
  if d then (RelativeRead.probe (d,d)).append flightWord91 else RelativeRead.probe (d,d)

def full94 (d : Bool) := (before94 d).append sameWord.val.2

end Seeker.Handoff094

end

section

open APFPaper1.Continuation APFPaper6 LawsOfForm APFOne APFOne.TurnWriter APFOne.OccupiedFlight

open APFMark.Inside APFOccupant.HeldRing

open Seeker.Contact (Memory)

open Seeker.Dispatch (keys)

open Seeker.Load084

namespace Seeker.Held094

def afterKnocks94 : Memory := knockSecond (knockSecond (chart94 false false))

def twoKnocks94 := once84.append once84

end Seeker.Held094

end

section

open APFPaper1.Continuation APFPaper6 APFOne APFOne.OccupiedFlight APFOne.FieldContinuation

open Seeker.Dispatch (keys)

open Seeker.Held094 Seeker.Handoff094

namespace Seeker.Choice094

def returnWord94 (late : Bool) := reset94.append (full94 late)

def path94 (late : Bool) := tap94.append (returnWord94 late)

def branch94 (C : NNReal) (b : Bool) : Tree (Option Bool) gTwo :=
  .attempt C (returnWord94 b) (.leaf (some b)) (.leaf none)

def policy94 (C : NNReal) : Tree (Option Bool) gTwo :=
  .attempt C tap94 (.look (fun listed => listed d94) (branch94 C true) (branch94 C false)) (.leaf none)

end Seeker.Choice094

end

section

open APFPaper1.Continuation APFPaper6 APFOne APFOne.OccupiedFlight APFOne.FieldContinuation

open APFOne.TurnWriter

open APFMark.Inside LawsOfForm

open APFOccupant.AnyRings

open Seeker.Dispatch (Room)

open Seeker.Domain089 Seeker.Ports093 Seeker.Held094 Seeker.Handoff094 Seeker.Choice094

namespace Seeker.RawPath094

def raw94 : Room := ((start94 true).1,afterKnocks94)

end Seeker.RawPath094

end

section

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open APFPaper6.TwoWays (Joint2 singlet)

open APFPaper6.TwoWaysGrid (onlyAtJ)

open APFOne.TurnWriter APFOne.OccupiedFlight

open APFOne.TicksBeforePair (site)

open APFOne.FirstPairRecord (start)

open APFOne.LoadedInlet (fly)

open Seeker.Contact (Memory)

open Seeker.Derivation (flatFinish sameWord zeroGain)

open Seeker.Dispatch (keys)

open Seeker.Pair083 (named83)

open Seeker.Price086 (bill86)

open Seeker.Return (satisfies)

open Seeker.Lineage091

open Seeker.Ports093 Seeker.Phase093 Seeker.Modes093

open APFOccupant.Sum508

namespace Seeker.Note156

def portVector : Vec 2 := ![4,-4]

end Seeker.Note156

end
