/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-10; not gated, not reviewed)
name: APFSeeker_trial_091_six_ticks_at_no_added_address_the_home_reading_that_opens_the_writer_the_named_return_and_the_suppliers_they_use
title: Trial 091: the six ticks run at no added address, the home reading opens the original writer, the named return, and the supplier lemmas they use
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Seeker 108 and 108A (the trial 091 imports for Sib 319 and record 161), on the author's
 word to this seat of 2026-12-10 15:40: "proceed". Lifted from the Seeker's side-tree files RingBasin, GateOrder, SourceHandoff, ReturnSettle, Same83, Family89, Singleton89, Finish89, Named89, Flight91, Home91, Return91:
 only the declarations the proofs of wholeHome91, sixRuns91, homeFilter91, nineState91, atTwelve91, againAtHome91
 and namedReturn91 use that are in neither the master nor library L1 nor the compact 097 certificate.
status: PROVED. The Seeker's proofs, unchanged.
statement: sixRuns91 (the next six ticks run, charging nothing); homeFilter91 (the full home reading is wholeHome91 and nonzero); namedReturn91 (the named return); with lapRuns91, homeValue91, rewritten91, returnedField91, reuseFromSix91 and the 089, ring-basin, gate-order and return-settle lemmas they use.
note: Faithfulness: compared with the side-tree originals by elaborated statements and proof terms. File-level
 resource-limit options of the originals are not carried; none is needed.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_AContextOfAnyNumberOfHeldRingsItsWaysAFamilyItsTallyAndItsNumberOneGaussianNumberForEachRing
import Definitions.Def_APFOriented_OrientedMultiplicityMarksDrawnSideBySideAddAndAMarkBesideItsReverseLeavesNothingACandidateBasementSentence
import Definitions.Def_APFPaper5_K1_PutBackUpToAChangeThePerturbationsCannotSee
import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.FinCases
import Theorems.Thm_APFOccupant_a_held_rings_own_distinctions_are_two_its_four_held_states_are_told_apart_by_marks_3_and_7_and_by_no_one_mark
import Definitions.Def_APFSeeker_SharedWordsFromRingDescent
import Definitions.Def_APFSeeker_SharedWordsFromServingMotion
import Definitions.Def_APFSeeker_SharedWordsFromRingProbe
import Definitions.Def_APFSeeker_SharedWordsFromSumReading508
import Definitions.Def_APFSeeker_SharedWordsFromTurnWriter
import Definitions.Def_APFSeeker_SharedWordsFromMissingMate
import Definitions.Def_APFSeeker_SharedWordsFromRetarget
import Definitions.Def_APFSeeker_SharedWordsFromSettledPair
import Definitions.Def_APFSeeker_SharedWordsFromOriginalFlights
import Definitions.Def_APFSeeker_SharedWordsFromRelativeRead
import Definitions.Def_APFSeeker_SharedWordsFromRelativeProbe
import Definitions.Def_APFSeeker_SharedWordsFromFirstPairRecord
import Definitions.Def_APFSeeker_SharedWordsFromTicksBeforePair
import Definitions.Def_APFSeeker_SharedWordsFromSignInputs
import Definitions.Def_APFSeeker_SharedWordsFromSignRequirement
import Definitions.Def_APFSeeker_SharedWordsFromCornerScalar
import Definitions.Def_APFSeeker_SharedWordsFromIndependentPackets
import Definitions.Def_APFSeeker_SharedWordsFromWriterBoundary
import Definitions.Def_APFSeeker_SharedWordsFromContactGate
import Definitions.Def_APFSeeker_SharedWordsFromAfterProduct
import Definitions.Def_APFSeeker_SharedWordsFromReturnLive
import Definitions.Def_APFSeeker_SharedWordsFromReturnCycle
import Definitions.Def_APFSeeker_SharedWordsFromDispatchGuard
import Definitions.Def_APFSeeker_SharedWordsFromDispatchContact
import Definitions.Def_APFSeeker_SharedWordsFromDispatchUnit
import Definitions.Def_APFSeeker_SharedWordsFromCouplingPlate
import Definitions.Def_APFSeeker_SharedWordsFromCouplingReal
import Definitions.Def_APFSeeker_SharedWordsFromCheckBodies
import Definitions.Def_APFSeeker_SharedWordsFromThrough73
import Definitions.Def_APFSeeker_SharedWordsFromChart84
import Definitions.Def_APFSeeker_SharedWordsFromPrice86
import Definitions.Def_APFSeeker_SharedWordsFromCells90
import Definitions.Def_APFSeeker_SharedWordsFromHeld94
import Theorems.Thm_APFSeeker_the_compact_097_certificate_held_two_member_families_on_the_canonical_domain_their_retained_finish_and_the_two_family_ends
import Definitions.Def_APFSeeker_SharedWordsFromLocalInlet
import Definitions.Def_APFSeeker_SharedWordsFromFlight91
import Definitions.Def_APFSeeker_SharedWordsFromReturn91
import Definitions.Def_APFSeeker_SharedWordsFromContinued91
import Definitions.Def_APFSeeker_SharedWordsFromSame83
import Definitions.Def_APFSeeker_SharedWordsFromGateOrder
import Definitions.Def_APFSeeker_SharedWordsFromSourceHandoff
import Definitions.Def_APFSeeker_SharedWordsFromContactCode
import Definitions.Def_APFSeeker_SharedWordsFromOriginPoint
import Definitions.Def_APFSeeker_SharedWordsFromReturnMarks
import Definitions.Def_APFSeeker_SharedWordsFromReturnSettle
import Definitions.Def_APFSeeker_SharedWordsFromControlWire
import Definitions.Def_APFSeeker_SharedWordsFromThrough55
import Definitions.Def_APFSeeker_SharedWordsFromWire82
import Definitions.Def_APFSeeker_SharedWordsFromAction82
import Definitions.Def_APFSeeker_SharedWordsFromSweep84
import Definitions.Def_APFSeeker_SharedWordsFromAxes84
import Definitions.Def_APFSeeker_SharedWordsFromAlign85
import Definitions.Def_APFSeeker_SharedWordsFromFocus85
import Definitions.Def_APFSeeker_SharedWordsFromPackets85
import Definitions.Def_APFSeeker_SharedWordsFromUnique85
import Definitions.Def_APFSeeker_SharedWordsFromService85
import Definitions.Def_APFSeeker_SharedWordsFromServiceLocal92
import Definitions.Def_APFSeeker_SharedWordsFromPhase93
import Definitions.Def_APFSeeker_SharedWordsFromPorts93
import Definitions.Def_APFSeeker_SharedWordsFromModes93
import Definitions.Def_APFSeeker_SharedWordsFromCover93
import Definitions.Def_APFSeeker_SharedWordsFromPairing90
import Definitions.Def_APFSeeker_TrialNineOneTheHomeAndReturnWordsAndTheWordsTheirProofsUse

-- Original module RingBasin
section
set_option autoImplicit false
open APFPaper5.K1.SideAndRing LawsOfForm
namespace APFOne.RingBasin

theorem bits_pack (s : Fin 8 → Bool) : bits (pack s) = s := by
  funext i
  fin_cases i <;> simp only [bits, pack, BitVec.getLsbD_cons] <;> first | rfl | (change (BitVec.ofBool (s 0)).getLsbD 0 = s 0; cases s 0 <;> rfl)

theorem decode_encode (z : APFPaper5.K1.SideAndRing.St) : decode (encode z) = z :=
  Prod.ext rfl (bits_pack z.2)

private theorem bits_injective : Function.Injective bits := by
  intro a b e
  exact BitVec.eq_of_getLsbD_eq_iff.mpr (fun k h => congrFun e ⟨k,h⟩)

private theorem held_code (v : Packed) : held (decode v) ↔ gate v.1 v.2 = v.2 := by
  change eightStep v.1 (bits v.2) = bits v.2 ↔ _
  rw [← bits_injective.eq_iff (a := gate v.1 v.2) (b := v.2)]
  simp only [gate,bits_pack]

theorem count_test_iff_held (v : Packed) :
    settledCode v = true ↔ held (decode v) := by
  rw [held_code]
  have checked : ∀ a : Bool, ∀ k : Fin 256,
      let w := BitVec.ofNat 8 k.val
      settledCode (a,w) = true ↔ gate a w = w := by decide +kernel
  obtain ⟨a,w⟩ := v
  simpa using checked a ⟨w.toNat,w.isLt⟩
end APFOne.RingBasin
end

-- Original module GateOrder
section
set_option autoImplicit false
open LawsOfForm APFPaper5.K1.SideAndRing
namespace APFOne.GateOrder

private theorem decode_gate (i : Fin 8) (v : RingBasin.Packed) :
    RingBasin.decode (packedGate i v) = refresh i (RingBasin.decode v) := by
  have correct : ∀ a : Bool, ∀ k : Fin 256, ∀ i j : Fin 8,
      let w := (a,BitVec.ofNat 8 k.val)
      (RingBasin.decode (packedGate i w)).2 j = (refresh i (RingBasin.decode w)).2 j := by decide +kernel
  obtain ⟨a,w⟩ := v
  exact Prod.ext rfl (funext fun j => by simpa using correct a ⟨w.toNat,w.isLt⟩ i j)

private theorem decode_run (order : List (Fin 8)) (v : RingBasin.Packed) :
    RingBasin.decode (packedRun order v) = run order (RingBasin.decode v) := by
  induction order generalizing v with
  | nil => rfl
  | cons i t ih => exact (ih _).trans (congrArg (run t) (decode_gate i v))

/-- Two sweeps of this single, fixed, data-independent order settle every
eight-gate preparation, for either unchanged drive. -/
theorem two_sweeps_settle (z : RingState) : held (run (settlingOrder ++ settlingOrder) z) := by
  have table : ∀ d : Bool, (List.range 256).all (fun k =>
    RingBasin.settledCode (packedRun (settlingOrder ++ settlingOrder) (d,BitVec.ofNat 8 k))) = true := by
    decide +kernel
  let v := RingBasin.encode z
  have h := (List.all_eq_true.mp (table v.1)) v.2.toNat (List.mem_range.mpr v.2.isLt)
  have ok : RingBasin.settledCode (packedRun (settlingOrder ++ settlingOrder) v) = true := by simpa using h
  have fixed := (RingBasin.count_test_iff_held _).mp ok
  rw [decode_run,RingBasin.decode_encode] at fixed
  exact fixed
end APFOne.GateOrder
end

-- Original module SourceHandoff
section
set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open APFMark.Inside (twoModulators)
namespace APFOne.SourceHandoff

theorem free : charge ingress = ∅ := by
  simp [ingress,liftGrid,charge,keptByFragments,keptFrag,TiedGrid.kf]
end APFOne.SourceHandoff
end

-- Original module ReturnSettle
section
set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (gainPair zeroJ JField)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open APFOne.IndependentInlet (Amp)
open Seeker.RingTest Seeker.Settled
open Seeker.Contact (pole Memory)
open APFPaper6.TwoWaysGrid (pairF tickFirst tickSecond the_rule_for_the_first_way_carries_a_pair_as_a_pair the_rule_for_the_second_way_carries_a_pair_as_a_pair)
open Seeker.Origin

open APFMark.Inside (twoModulators)
open Seeker.After
open APFPaper6.TwoWaysGrid (onlyAtJ)
namespace Seeker.Return
open APFMark.Inside (readsCell firstOf secondOf firstRingWire secondRingWire firstCellIn secondCellIn Wire runWire sideAt)
open APFPaper5.K1.SideAndRing (held)

theorem pairedGate (i : Fin 8) (s : St gTwo) :
    L (update i s) = GateOrder.refresh i (L s) ∧
    R (update i s) = GateOrder.refresh i (R s) := by
  constructor <;> apply Prod.ext
  · fin_cases i <;> rfl
  · funext j; fin_cases i <;> fin_cases j <;> rfl
  · fin_cases i <;> rfl
  · funext j; fin_cases i <;> fin_cases j <;> rfl

theorem freeChange (i : Fin 8) : keptFrag gTwo _ _ (changeBoth i) = ∅ := by
  have e (v : APFMark.Inside.St twoModulators) (k : Fin 2) :
      sideAt _ twoModulators.content k (runWire _ (pairWire i) v) =
      sideAt _ twoModulators.content k v := by fin_cases i <;> fin_cases k <;> rfl
  have a : APFMark.Words.keptFrag twoModulators _ _ (.wire twoModulators (pairWire i)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro k mem
    obtain ⟨z,changed⟩ := (APFMark.Words.what_a_wire_keeps _ _ _).mp mem
    exact changed (e z k)
  change (APFMark.Words.keptFrag twoModulators _ _ (.wire twoModulators (pairWire i))).map (inrE gTwo) = ∅
  rw [a,Finset.map_empty]

theorem pairRun (xs : List (Fin 8)) (s : St gTwo) :
    Executes step (pass xs) s (settle xs s) ∧ charge (pass xs) = ∅ ∧
    (settle xs s).1 = s.1 ∧ L (settle xs s) = GateOrder.run xs (L s) ∧
    R (settle xs s) = GateOrder.run xs (R s) := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | cons i xs ih =>
    obtain ⟨go,cost,grid,left,right⟩ := ih (update i s)
    refine ⟨⟨_,⟨trivial,rfl⟩,go⟩,?_,grid,?_,?_⟩
    · change keptFrag gTwo _ _ (changeBoth i) ∪ charge (pass xs) = ∅
      rw [freeChange,cost,Finset.empty_union]
    · rw [(pairedGate i s).1] at left
      exact left
    · rw [(pairedGate i s).2] at right
      exact right

theorem stableInput (xs : List (Fin 8)) (z : GateOrder.RingState) :
    (GateOrder.run xs z).1 = z.1 := by
  induction xs generalizing z with
  | nil => rfl
  | cons i xs ih => exact ih (GateOrder.refresh i z)

theorem bothSettled (s : St gTwo) :
    held (L (settled s)) ∧ held (R (settled s)) ∧
    (L (settled s)).1 = (L s).1 ∧ (R (settled s)).1 = (R s).1 := by
  obtain ⟨_,_,_,a,b⟩ := pairRun order s
  unfold settled
  rw [a,b]
  exact ⟨GateOrder.two_sweeps_settle _,GateOrder.two_sweeps_settle _,stableInput _ _,stableInput _ _⟩
end Seeker.Return
end

-- Original module Same83
section
set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (gainPair zeroJ JField)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open APFOne.IndependentInlet (Amp)
open Seeker.RingTest Seeker.Settled
open Seeker.Contact (pole Memory)
open APFPaper6.TwoWaysGrid (pairF tickFirst tickSecond the_rule_for_the_first_way_carries_a_pair_as_a_pair the_rule_for_the_second_way_carries_a_pair_as_a_pair)
open Seeker.Origin

open APFMark.Inside (twoModulators)
open Seeker.After
open APFPaper6.TwoWaysGrid (onlyAtJ)
open Seeker.Return

open Seeker.Dispatch


open APFPaper6.TwoWaysGrid (swapJ)

open Seeker.Coupling
open Seeker.Derivation
open APFClosedWorld.Occupant

open Seeker.FieldNetwork




namespace Seeker.Pair083


open LawsOfForm (Expr value)
open APFMark.Inside (Wire drawCell runWire knockSecondWire knockSecond firstOf secondOf readsCell)
open APFPaper5.K1.SideAndRing (held)

open APFOne.LoadedInlet (fly)

open APFPaper6.TwoWaysGrid (the_records_of_the_rule_for_the_two_ways_come_to_the_same_in_either_order)

open LawsOfForm (eightStep settle)
open APFMark.Inside (secondRingWire secondCellIn feedBack)
open APFOne.Quarter (LinksQ StQ stepQO actQO runsQO InClassQO)
open APFOne.FirstPairRecord (start target)
open APFSib.Links (tickSecondThrough tickThrough)
open APFPaper6.TwoWaysGrid (openAt madeF openFirstAt openSecondAt madeFirstF madeSecondF)
open APFOne.Quarter (DistQ DeltaQ renameQ forgetQ RespectsQ)
open APFSib.Links (iPow iTurn trueFrom iTurn_apply)
open APFPaper6.MarkWorld (relay)
open APFPaper6.TwoWays (opOn cmul)
open APFSib.Links (tickFirstThrough)
open APFOne.CornerScalar (num joint field state)


open APFBridge
open APFOne.FirstPairRecord (rawJoint)

open Seeker.ClosureTest APFOne.TubeForm Seeker.Tube038 Seeker.Fixed039
open APFPaper6.TwoWays (Joint2)

open APFOne.TheHandOfAPlace (tubeLinks)
open APFOne.SixTicksHome (readHome)
open APFSib.EveryTickWordSpreads (runTicks)
open Seeker.Interact072
open APFOne.SixTicksHome (axes)
open APFOne.OpposedHome (opposedAtHome)
open APFOne.IncomingSix (east west before paidPart fromCell compareGain upper lower lastStep)
open APFOne.TicksAsWords (ticksSecond)


open APFPaper6.TwoWays (pairOf quarter jquarter singlet)
open Seeker.Joint082
open APFOne.TurnWriter (knock)

theorem first83 (C : NNReal) (hr : Respects C) (b : Bool) :
    (flatCut b named83).1.1 (pairKey site) = false ∧
    step gTwo gTwo (writer site) (flatCut b named83) (flatWrite named83) ∧
    (flatWrite named83).1.1 (pairKey site) = true ∧
    cls C (flatWrite named83) = (alignTwo C hr site).carrier ∧
    (flatWrite named83).1.2 site site = joint zeroGain singlet ∧
    (occTwo site).1.2 site site = singlet := by
  have h := flatResult b named83
  have atHome : (occTwo site).1.2 site site = singlet := by
    change onlyAtJ site site singlet site site = _
    simp [onlyAtJ]
  refine ⟨rfl,⟨h.1,h.2.symm⟩,by change decide (pairKey site = pairKey site) = true; exact decide_eq_true rfl,
    CornerScalar.physical C zeroGain (by decide) (g := gTwo) (occTwo site),?_,atHome⟩
  change joint zeroGain ((occTwo site).1.2 site site) = _
  rw [atHome]
end Seeker.Pair083
end

-- Original module Singleton89
section
set_option autoImplicit false
open APFOccupant.AnyRings APFOriented APFPaper5.K1.SideAndRing
open APFOne
open APFOne.FirstPairRecord (start)
open APFMark.Inside (firstOf secondOf readsCell twoModulators)
open Seeker.Contact (Memory)
open APFOne.TicksBeforePair (site)
open APFPaper1.Continuation APFPaper6.TurnRule3 LawsOfForm
namespace Seeker.Domain089

/-- The two ring states include all eighteen off-list values, in order. -/
theorem offlist89 (m n : Memory) (h : context89 m = context89 n) :
    ∀ j, value (m.2 j) = value (n.2 j) := by
  have left : readsCell (firstOf m) = readsCell (firstOf n) := congrFun h 0
  have right : readsCell (secondOf m) = readsCell (secondOf n) := congrFun h 1
  have u := congrArg Prod.fst left
  have v := congrArg Prod.fst right
  have r := congrArg Prod.snd left
  have s := congrArg Prod.snd right
  intro j
  fin_cases j <;> first
    | exact u
    | exact v
    | exact congrFun r 0 | exact congrFun r 1 | exact congrFun r 2 | exact congrFun r 3
    | exact congrFun r 4 | exact congrFun r 5 | exact congrFun r 6 | exact congrFun r 7
    | exact congrFun s 0 | exact congrFun s 1 | exact congrFun s 2 | exact congrFun s 3
    | exact congrFun s 4 | exact congrFun s 5 | exact congrFun s 6 | exact congrFun s 7
end Seeker.Domain089
end

-- Original module Finish89
section
set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (gainPair zeroJ JField)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open APFOne.IndependentInlet (Amp)
open Seeker.RingTest Seeker.Settled
open Seeker.Contact (pole Memory)
open APFPaper6.TwoWaysGrid (pairF tickFirst tickSecond the_rule_for_the_first_way_carries_a_pair_as_a_pair the_rule_for_the_second_way_carries_a_pair_as_a_pair)
open Seeker.Origin

open APFMark.Inside (twoModulators)
open Seeker.After
open APFPaper6.TwoWaysGrid (onlyAtJ)
open Seeker.Return

open Seeker.Dispatch


open APFPaper6.TwoWaysGrid (swapJ)

open Seeker.Coupling
open Seeker.Derivation
open APFClosedWorld.Occupant

open Seeker.FieldNetwork




namespace Seeker.Domain089


open LawsOfForm (Expr value)
open APFMark.Inside (Wire drawCell runWire knockSecondWire knockSecond firstOf secondOf readsCell)
open APFPaper5.K1.SideAndRing (held)

open APFOne.LoadedInlet (fly)

open APFPaper6.TwoWaysGrid (the_records_of_the_rule_for_the_two_ways_come_to_the_same_in_either_order)

open LawsOfForm (eightStep settle)
open APFMark.Inside (secondRingWire secondCellIn feedBack)
open APFOne.Quarter (LinksQ StQ stepQO actQO runsQO InClassQO)
open APFOne.FirstPairRecord (start target)
open APFSib.Links (tickSecondThrough tickThrough)
open APFPaper6.TwoWaysGrid (openAt madeF openFirstAt openSecondAt madeFirstF madeSecondF)
open APFOne.Quarter (DistQ DeltaQ renameQ forgetQ RespectsQ)
open APFSib.Links (iPow iTurn trueFrom iTurn_apply)
open APFPaper6.MarkWorld (relay)
open APFPaper6.TwoWays (opOn cmul)
open APFSib.Links (tickFirstThrough)
open APFOne.CornerScalar (num joint field state)


open APFBridge
open APFOne.FirstPairRecord (rawJoint)

open Seeker.ClosureTest APFOne.TubeForm Seeker.Tube038 Seeker.Fixed039
open APFPaper6.TwoWays (Joint2)

open APFOne.TheHandOfAPlace (tubeLinks)
open APFOne.SixTicksHome (readHome)
open APFSib.EveryTickWordSpreads (runTicks)
open Seeker.Interact072
open APFOne.SixTicksHome (axes)
open APFOne.OpposedHome (opposedAtHome)
open APFOne.IncomingSix (east west before paidPart fromCell compareGain upper lower lastStep)
open APFOne.TicksAsWords (ticksSecond)


open APFPaper6.TwoWays (pairOf quarter jquarter singlet)
open Seeker.Joint082
open APFOne.TurnWriter (knock)
open Seeker.Pair083
open APFMark.Inside (knockFirst signZ)
open APFOne.FieldContinuation (terminal)
open Seeker.Load084



open Seeker.Source085
open APFMark.Inside (sideAt knockFirstWire)
open Seeker.Price086



open APFOccupant.AnyRings
open APFOriented APFMark.Inside LawsOfForm
noncomputable section

theorem retainedOwn89 (m : Memory) (i : Fin (twoModulators.dims.1 + 1)) :
    value ((flatFinish m).2.1 i) = true := by
  change value (drawCell twoModulators.dims (flatWrite m).2
    (.beside (embed (marksAt twoModulators Finset.univ i)) (.var i.val))) = true
  have markedHere (j : Fin (twoModulators.dims.1+1)) : marksAt twoModulators Finset.univ j = marked := by
    simp [marksAt,APFMark.Listed.marksAt]
  rw [markedHere]
  rfl

private theorem finishOff89 (m : Memory) (j : Fin 18) :
    (flatFinish m).2.2 j = m.2 j :=
  a_cell_off_the_list_drawn_is_that_cell twoModulators.dims (flatWrite m).2 j

private theorem ringsFromOff89 (m n : Memory)
    (same : ∀ j, value (m.2 j) = value (n.2 j)) : context89 m = context89 n := by
  funext i
  fin_cases i
  · change readsCell (firstOf m) = readsCell (firstOf n)
    apply Prod.ext (same 0)
    funext k
    exact same ⟨k.succ.val,Nat.lt_of_lt_of_le k.succ.isLt (by decide)⟩
  · change readsCell (secondOf m) = readsCell (secondOf n)
    apply Prod.ext (same 9)
    funext k
    exact same ⟨k.succ.val+9,Nat.add_lt_add_right k.succ.isLt 9⟩

theorem carriedRing89 (m : Memory) : context89 (flatFinish m).2 = context89 m :=
  ringsFromOff89 _ _ (fun j => congrArg value (finishOff89 m j))
end
end Seeker.Domain089
end

-- Original module Named89
section
set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (gainPair zeroJ JField)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open APFOne.IndependentInlet (Amp)
open Seeker.RingTest Seeker.Settled
open Seeker.Contact (pole Memory)
open APFPaper6.TwoWaysGrid (pairF tickFirst tickSecond the_rule_for_the_first_way_carries_a_pair_as_a_pair the_rule_for_the_second_way_carries_a_pair_as_a_pair)
open Seeker.Origin

open APFMark.Inside (twoModulators)
open Seeker.After
open APFPaper6.TwoWaysGrid (onlyAtJ)
open Seeker.Return

open Seeker.Dispatch


open APFPaper6.TwoWaysGrid (swapJ)

open Seeker.Coupling
open Seeker.Derivation
open APFClosedWorld.Occupant

open Seeker.FieldNetwork




namespace Seeker.Domain089


open LawsOfForm (Expr value)
open APFMark.Inside (Wire drawCell runWire knockSecondWire knockSecond firstOf secondOf readsCell)
open APFPaper5.K1.SideAndRing (held)

open APFOne.LoadedInlet (fly)

open APFPaper6.TwoWaysGrid (the_records_of_the_rule_for_the_two_ways_come_to_the_same_in_either_order)

open LawsOfForm (eightStep settle)
open APFMark.Inside (secondRingWire secondCellIn feedBack)
open APFOne.Quarter (LinksQ StQ stepQO actQO runsQO InClassQO)
open APFOne.FirstPairRecord (start target)
open APFSib.Links (tickSecondThrough tickThrough)
open APFPaper6.TwoWaysGrid (openAt madeF openFirstAt openSecondAt madeFirstF madeSecondF)
open APFOne.Quarter (DistQ DeltaQ renameQ forgetQ RespectsQ)
open APFSib.Links (iPow iTurn trueFrom iTurn_apply)
open APFPaper6.MarkWorld (relay)
open APFPaper6.TwoWays (opOn cmul)
open APFSib.Links (tickFirstThrough)
open APFOne.CornerScalar (num joint field state)


open APFBridge
open APFOne.FirstPairRecord (rawJoint)

open Seeker.ClosureTest APFOne.TubeForm Seeker.Tube038 Seeker.Fixed039
open APFPaper6.TwoWays (Joint2)

open APFOne.TheHandOfAPlace (tubeLinks)
open APFOne.SixTicksHome (readHome)
open APFSib.EveryTickWordSpreads (runTicks)
open Seeker.Interact072
open APFOne.SixTicksHome (axes)
open APFOne.OpposedHome (opposedAtHome)
open APFOne.IncomingSix (east west before paidPart fromCell compareGain upper lower lastStep)
open APFOne.TicksAsWords (ticksSecond)


open APFPaper6.TwoWays (pairOf quarter jquarter singlet)
open Seeker.Joint082
open APFOne.TurnWriter (knock)
open Seeker.Pair083
open APFMark.Inside (knockFirst signZ)
open APFOne.FieldContinuation (terminal)
open Seeker.Load084



open Seeker.Source085
open APFMark.Inside (sideAt knockFirstWire)
open Seeker.Price086



open APFOccupant.AnyRings
open APFOriented APFMark.Inside LawsOfForm
noncomputable section

private theorem sweepOwn89 (l : List (Fin 8)) (s : Room) (i : Fin 2) :
    value ((Return.settle l s).2.1 i) = value (s.2.1 i) := by
  induction l generalizing s with
  | nil => rfl
  | cons k l ih =>
    change value ((Return.settle l (Return.update k s)).2.1 i) = _
    rw [ih]
    fin_cases i <;> rfl

private theorem sweepRing89 (s t : Room) (ctx : context89 s.2 = context89 t.2) :
    context89 (Return.settled s).2 = context89 (Return.settled t).2 := by
  obtain ⟨_,_,_,l,r⟩ := Return.pairRun Return.order s
  obtain ⟨_,_,_,l',r'⟩ := Return.pairRun Return.order t
  have a : Return.L s = Return.L t := congrFun ctx 0
  have b : Return.R s = Return.R t := congrFun ctx 1
  funext i
  fin_cases i
  · exact l.trans ((congrArg (GateOrder.run Return.order) a).trans l'.symm)
  · exact r.trans ((congrArg (GateOrder.run Return.order) b).trans r'.symm)

theorem postFamily89 (m : Memory) :
    context89 (afterService89 m).2 = context89 (stable84 m) ∧
    (∀ i, held (context89 (afterService89 m).2 i)) ∧
    family89 (afterService89 m).2 = family89 (flatFinish (stable84 m)).2 := by
  have c := sweepRing89 (flatFinish m) (start site false m) (carriedRing89 m)
  obtain ⟨l,r,_,_⟩ := Return.bothSettled (flatFinish m)
  refine ⟨c,?_,?_⟩
  · intro i
    fin_cases i
    · exact l
    · exact r
  · exact congrArg (fun z : CtxN 2 => [z]) (c.trans (carriedRing89 _).symm)

/-- The unmodified original service followed by the existing sweep has the same
    full original profile as service from the swept memory. -/
theorem postProfile89 (C : NNReal) (m : Memory) :
    InClass C gTwo (afterService89 m) = InClass C gTwo (flatFinish (stable84 m)) := by
  have c := (postFamily89 m).1.trans (carriedRing89 _).symm
  apply ReturnTest.agree_gives_same_profile
  refine ⟨(Return.pairRun Return.order (flatFinish m)).2.2.1,?_,offlist89 _ _ c⟩
  intro i
  exact (sweepOwn89 _ _ i).trans ((retainedOwn89 m i).trans (retainedOwn89 (stable84 m) i).symm)

/-- First run the original named service. Its first write reaches the designated
    carrier. The appended free sweep gives a held singleton at that trial's finish. -/
theorem namedFirst89 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    let m := named83
    let x := start site b m
    let z := afterService89 m
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧
    InClass C gTwo x sameWord.val ∧ Executes step Coupling.trial x (flatFinish m) ∧
    Executes step Coupling.motion x (flatCut b m) ∧
    (flatCut b m).1.1 (pairKey site) = false ∧ step gTwo gTwo (writer site) (flatCut b m) (flatWrite m) ∧
    (flatWrite m).1.1 (pairKey site) = true ∧ cls C (flatWrite m) = (alignTwo C hr site).carrier ∧
    Executes step (pKeepTwo site).val.2 (flatWrite m) (flatFinish m) ∧
    satisfies C hr (flatFinish m) ∧ Executes step sweep84 (flatFinish m) z ∧ charge sweep84 = ∅ ∧
    Executes step serveThenSettle89 x z ∧ InClass C gTwo x ⟨gTwo,serveThenSettle89⟩ ∧
    charge serveThenSettle89 = keys ∧ (∀ ε : NNReal, bill86 ε serveThenSettle89 = 3*ε) ∧
    satisfies C hr z ∧ cls C z = cls C (flatFinish (stable84 m)) ∧ (∀ i, held (context89 z.2 i)) := by
  intro m x z
  obtain ⟨_,mem,_,joint,word,_,_,adm,go,_,met⟩ := occupied83 C hc hr b m
  obtain ⟨motion,writer,keep⟩ := six83 b m
  obtain ⟨off,_,on,carrier,_,_⟩ := first83 C hr b
  obtain ⟨sweep,free,_,_,_⟩ := Return.pairRun Return.order (flatFinish m)
  have allRun : Executes step serveThenSettle89 x z := (executes_append step _ _ _ _).mpr ⟨_,go,sweep⟩
  have chargeEq : charge serveThenSettle89 = keys := by
    change charge (Coupling.trial.append sweep84) = keys
    rw [charge_append,Coupling.cost.2.1,show charge sweep84 = ∅ from free,Finset.union_empty]
  have admitted : InClass C gTwo x ⟨gTwo,serveThenSettle89⟩ := by
    refine ⟨⟨_,allRun⟩,?_⟩
    change calibration gTwo (charge serveThenSettle89) ≤ cap C gTwo
    rw [chargeEq]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
  have eq : cls C z = cls C (flatFinish (stable84 m)) := Quot.sound (postProfile89 C m)
  have newMet := (originalRun C hc hr b (stable84 m)).2.2.2.2.2.1
  have metZ : satisfies C hr z := by
    intro t k
    rw [eq]
    exact newMet t k
  refine ⟨mem,joint,word,adm,go,motion,off,writer,on,carrier,keep,met,sweep,free,
    allRun,admitted,chargeEq,?_,metZ,eq,(postFamily89 m).2.1⟩
  intro ε
  unfold bill86
  rw [chargeEq,ServingMotion.exact_bill site,mul_comm]
end
end Seeker.Domain089
end

-- Original module Flight91
section
set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (gainPair zeroJ JField)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open APFOne.IndependentInlet (Amp)
open Seeker.RingTest Seeker.Settled
open Seeker.Contact (pole Memory)
open APFPaper6.TwoWaysGrid (pairF tickFirst tickSecond the_rule_for_the_first_way_carries_a_pair_as_a_pair the_rule_for_the_second_way_carries_a_pair_as_a_pair)
open Seeker.Origin

open APFMark.Inside (twoModulators)
open Seeker.After
open APFPaper6.TwoWaysGrid (onlyAtJ)
open Seeker.Return

open Seeker.Dispatch


open APFPaper6.TwoWaysGrid (swapJ)

open Seeker.Coupling
open Seeker.Derivation
open APFClosedWorld.Occupant

open Seeker.FieldNetwork




namespace Seeker.Lineage091


open LawsOfForm (Expr value)
open APFMark.Inside (Wire drawCell runWire knockSecondWire knockSecond firstOf secondOf readsCell)
open APFPaper5.K1.SideAndRing (held)

open APFOne.LoadedInlet (fly)

open APFPaper6.TwoWaysGrid (the_records_of_the_rule_for_the_two_ways_come_to_the_same_in_either_order)

open LawsOfForm (eightStep settle)
open APFMark.Inside (secondRingWire secondCellIn feedBack)
open APFOne.Quarter (LinksQ StQ stepQO actQO runsQO InClassQO)
open APFOne.FirstPairRecord (start target)
open APFSib.Links (tickSecondThrough tickThrough)
open APFPaper6.TwoWaysGrid (openAt madeF openFirstAt openSecondAt madeFirstF madeSecondF)
open APFOne.Quarter (DistQ DeltaQ renameQ forgetQ RespectsQ)
open APFSib.Links (iPow iTurn trueFrom iTurn_apply)
open APFPaper6.MarkWorld (relay)
open APFPaper6.TwoWays (opOn cmul)
open APFSib.Links (tickFirstThrough)
open APFOne.CornerScalar (num joint field state)


open APFBridge
open APFOne.FirstPairRecord (rawJoint)

open Seeker.ClosureTest APFOne.TubeForm Seeker.Tube038 Seeker.Fixed039
open APFPaper6.TwoWays (Joint2)

open APFOne.TheHandOfAPlace (tubeLinks)
open APFOne.SixTicksHome (readHome)
open APFSib.EveryTickWordSpreads (runTicks)
open Seeker.Interact072
open APFOne.SixTicksHome (axes)
open APFOne.OpposedHome (opposedAtHome)
open APFOne.IncomingSix (east west before paidPart fromCell compareGain upper lower lastStep)
open APFOne.TicksAsWords (ticksSecond)


open APFPaper6.TwoWays (pairOf quarter jquarter singlet)
open Seeker.Joint082
open APFOne.TurnWriter (knock)
open Seeker.Pair083
open APFMark.Inside (knockFirst signZ)
open APFOne.FieldContinuation (terminal)
open Seeker.Load084



open Seeker.Source085
open APFMark.Inside (sideAt knockFirstWire)
open Seeker.Price086



open APFOccupant.AnyRings
noncomputable section
open APFOriented
open Seeker.Domain089 APFMark.Inside LawsOfForm
open APFOriented
open Seeker.Domain089

theorem lapRuns91 (s t : Room) :
    (Executes step flightWord91 s t ↔ t = move91 s) ∧ charge flightWord91 = ∅ := by
  constructor
  · constructor
    · rintro ⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩,_,⟨_,rfl⟩,rfl⟩
      rfl
    · rintro rfl
      exact ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
  · exact APFOne.SourceHandoff.free

/-- The next six ticks follow from the reached three-tick endpoint. -/
theorem sixRuns91 (s t : Room) :
    (Executes step nextSix91 s t ↔ t = move91 (move91 s)) ∧ charge nextSix91 = ∅ := by
  constructor
  · rw [nextSix91,executes_append]
    constructor
    · rintro ⟨u,left,right⟩
      rw [(lapRuns91 _ _).1.mp left] at right
      exact (lapRuns91 _ _).1.mp right
    · rintro rfl
      exact ⟨_,(lapRuns91 _ _).1.mpr rfl,(lapRuns91 _ _).1.mpr rfl⟩
  · rw [nextSix91,charge_append,(lapRuns91 s t).2,Finset.union_self]
end
end Seeker.Lineage091
end

-- Original module Home91
section
set_option autoImplicit false
open APFPaper6 APFPaper6.TwoWays APFPaper6.TwoWaysGrid
open APFOne.TicksBeforePair (site)
open APFOne.LoadedInlet (fly)
open Seeker.Derivation (flatFinish zeroGain)
open Seeker.Contact (Memory)
namespace Seeker.Lineage091

/-- The full, unmasked field reaches the original negative-pair writer. -/
theorem homeValue91 (m : Memory) :
    fly (fly (fly (fly (flatFinish m).1.2))) site site = wholeHome91 := by
  have loc : (flatFinish m).1.2 = onlyAtJ site site (APFOne.CornerScalar.joint zeroGain singlet) := by
    change APFOne.CornerScalar.field zeroGain (onlyAtJ site site singlet) = _
    rw [APFOne.CornerScalar.localized]
  rw [loc]
  decide +kernel

theorem homeFilter91 (m : Memory) :
    let j := fly (fly (fly (fly (flatFinish m).1.2))) site site
    gainPair false j = wholeHome91 ∧ gainPair false j ≠ zeroJ := by
  dsimp only
  rw [homeValue91]
  decide +kernel
end Seeker.Lineage091
end

-- Original module Return91
section
set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (gainPair zeroJ JField)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open APFOne.IndependentInlet (Amp)
open Seeker.RingTest Seeker.Settled
open Seeker.Contact (pole Memory)
open APFPaper6.TwoWaysGrid (pairF tickFirst tickSecond the_rule_for_the_first_way_carries_a_pair_as_a_pair the_rule_for_the_second_way_carries_a_pair_as_a_pair)
open Seeker.Origin

open APFMark.Inside (twoModulators)
open Seeker.After
open APFPaper6.TwoWaysGrid (onlyAtJ)
open Seeker.Return

open Seeker.Dispatch


open APFPaper6.TwoWaysGrid (swapJ)

open Seeker.Coupling
open Seeker.Derivation
open APFClosedWorld.Occupant

open Seeker.FieldNetwork




namespace Seeker.Lineage091


open LawsOfForm (Expr value)
open APFMark.Inside (Wire drawCell runWire knockSecondWire knockSecond firstOf secondOf readsCell)
open APFPaper5.K1.SideAndRing (held)

open APFOne.LoadedInlet (fly)

open APFPaper6.TwoWaysGrid (the_records_of_the_rule_for_the_two_ways_come_to_the_same_in_either_order)

open LawsOfForm (eightStep settle)
open APFMark.Inside (secondRingWire secondCellIn feedBack)
open APFOne.Quarter (LinksQ StQ stepQO actQO runsQO InClassQO)
open APFOne.FirstPairRecord (start target)
open APFSib.Links (tickSecondThrough tickThrough)
open APFPaper6.TwoWaysGrid (openAt madeF openFirstAt openSecondAt madeFirstF madeSecondF)
open APFOne.Quarter (DistQ DeltaQ renameQ forgetQ RespectsQ)
open APFSib.Links (iPow iTurn trueFrom iTurn_apply)
open APFPaper6.MarkWorld (relay)
open APFPaper6.TwoWays (opOn cmul)
open APFSib.Links (tickFirstThrough)
open APFOne.CornerScalar (num joint field state)


open APFBridge
open APFOne.FirstPairRecord (rawJoint)

open Seeker.ClosureTest APFOne.TubeForm Seeker.Tube038 Seeker.Fixed039
open APFPaper6.TwoWays (Joint2)

open APFOne.TheHandOfAPlace (tubeLinks)
open APFOne.SixTicksHome (readHome)
open APFSib.EveryTickWordSpreads (runTicks)
open Seeker.Interact072
open APFOne.SixTicksHome (axes)
open APFOne.OpposedHome (opposedAtHome)
open APFOne.IncomingSix (east west before paidPart fromCell compareGain upper lower lastStep)
open APFOne.TicksAsWords (ticksSecond)


open APFPaper6.TwoWays (pairOf quarter jquarter singlet)
open Seeker.Joint082
open APFOne.TurnWriter (knock)
open Seeker.Pair083
open APFMark.Inside (knockFirst signZ)
open APFOne.FieldContinuation (terminal)
open Seeker.Load084



open Seeker.Source085
open APFMark.Inside (sideAt knockFirstWire)
open Seeker.Price086



open APFOccupant.AnyRings
noncomputable section
open APFOriented
open Seeker.Domain089 APFMark.Inside LawsOfForm
open APFOriented
open Seeker.Domain089

/-- The physical writer stores the filtered joint at home. When the first record
    is already present, the same key remains in the existing book. -/
theorem rewritten91 (s : Room) (book : s.1.1 (pairKey site) = true) :
    (againAtHome91 s).1.1 = s.1.1 ∧ (againAtHome91 s).2 = s.2 ∧
    (againAtHome91 s).1.2 = onlyAtJ site site (gainPair false ((atTwelve91 s).1.2 site site)) := by
  refine ⟨?_,rfl,rfl⟩
  change Function.update s.1.1 (pairKey site) true = s.1.1
  funext r
  by_cases e : r = pairKey site
  · subst r
    rw [Function.update_self,book]
  · exact Function.update_of_ne e ..

/-- From a named service's finish, the original home filter permits the
    second writer on the actual full, unmasked field. -/
theorem returnedField91 (m : Memory) :
    let s := flatFinish m
    runs (writer site) (atTwelve91 s) ∧
    (againAtHome91 s).1.2 = onlyAtJ site site wholeHome91 := by
  intro s
  refine ⟨(homeFilter91 m).2,?_⟩
  change onlyAtJ site site (gainPair false ((atTwelve91 s).1.2 site site)) = _
  exact congrArg (onlyAtJ site site) (homeFilter91 m).1

/-- At six the next complete protocol begins. Nine is its midpoint,
    twelve its actual filter, followed immediately by its keeper. -/
theorem reuseFromSix91 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (s : Room)
    (opened : runs (writer site) (atTwelve91 s)) :
    let p := atSix91 s
    let q := nineState91 s
    let t := atTwelve91 s
    let v := againAtHome91 s
    let y := ServingMotion.finish v
    Executes step flightWord91 s (move91 s) ∧ Executes step flightWord91 (move91 s) p ∧
    Executes step nextSix91 s p ∧ Executes step Coupling.three p q ∧
    Executes step Coupling.three q t ∧ Executes step Coupling.motion p t ∧
    step gTwo gTwo (writer site) t v ∧ Executes step (pKeepTwo site).val.2 v y ∧
    Executes step sameWord.val.2 p y ∧ InClass C gTwo p sameWord.val ∧ satisfies C hr y ∧
    Executes step twiceTail91 s y ∧ charge twiceTail91 = keys := by
  intro p q t v y
  have toSix : Executes step nextSix91 s p := (sixRuns91 s p).1.mpr rfl
  have motion : Executes step Coupling.motion p t := (sixRuns91 p t).1.mpr rfl
  have writerStep : step gTwo gTwo (writer site) t v := ⟨opened,rfl⟩
  have paid : v.1.1 (pairKey site) = true := by
    change Function.update s.1.1 (pairKey site) true (pairKey site) = true
    exact Function.update_self ..
  have keeperStep : Executes step (pKeepTwo site).val.2 v y :=
    (ServingMotion.executes_iff site v y).2 ⟨paid,rfl⟩
  have secondUse : Executes step Coupling.trial p y :=
    (executes_append step Coupling.motion (writeServe site) p y).2
      ⟨t,motion,v,writerStep,keeperStep⟩
  have underCap : calibration gTwo (charge Coupling.trial) ≤ cap C gTwo := by
    rw [Coupling.cost.2.1]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
  have chargeEq : charge twiceTail91 = keys := by
    rw [twiceTail91,charge_append,(sixRuns91 s p).2,Finset.empty_union,Coupling.cost.2.1]
  exact ⟨(lapRuns91 _ _).1.mpr rfl,(lapRuns91 _ _).1.mpr rfl,toSix,(lapRuns91 _ _).1.mpr rfl,
    (lapRuns91 _ _).1.mpr rfl,motion,writerStep,keeperStep,secondUse,⟨⟨y,secondUse⟩,underCap⟩,
    FamilyRepair.established C hr site v paid,
    (executes_append step nextSix91 Coupling.trial s y).2 ⟨p,toSix,secondUse⟩,chargeEq⟩

/-- Both uses execute exactly the original process on the same history. The
    original first write reaches its designated carrier, and both complete
    services meet the entire carried family. Reusing the keys costs three ε. -/
theorem namedReturn91 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    let m := named83
    let x := start site b m
    let s := flatFinish m
    let p := atSix91 s
    let q := nineState91 s
    let t := atTwelve91 s
    let v := againAtHome91 s
    let y := ServingMotion.finish v
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧ InClass C gTwo x sameWord.val ∧
    Executes step sameWord.val.2 x s ∧ Executes step Coupling.motion x (flatCut b m) ∧
    (flatCut b m).1.1 (pairKey site) = false ∧ step gTwo gTwo (writer site) (flatCut b m) (flatWrite m) ∧
    (flatWrite m).1.1 (pairKey site) = true ∧ cls C (flatWrite m) = (alignTwo C hr site).carrier ∧
    satisfies C hr s ∧ Executes step nextSix91 s p ∧ Executes step Coupling.three p q ∧
    Executes step Coupling.three q t ∧ Executes step Coupling.motion p t ∧
    step gTwo gTwo (writer site) t v ∧ Executes step (pKeepTwo site).val.2 v y ∧
    (v.1.1 = s.1.1 ∧ v.2 = s.2 ∧ v.1.2 = onlyAtJ site site wholeHome91) ∧
    InClass C gTwo p sameWord.val ∧ Executes step sameWord.val.2 p y ∧ satisfies C hr y ∧
    Executes step twiceWhole91 x y ∧ InClass C gTwo x ⟨gTwo,twiceWhole91⟩ ∧
    charge twiceWhole91 = keys ∧ ∀ ε : NNReal, bill86 ε twiceWhole91 = 3*ε := by
  intro m x s p q t v y
  obtain ⟨a,j,w,ad,served,firstM,off,firstW,on,carrier,_,met,_⟩ := namedFirst89 C hc hr b
  obtain ⟨opened,fieldEq⟩ := returnedField91 m
  obtain ⟨_,_,freeSix,one,two,motion,secondW,keep,r,secondAd,met',tail,price⟩ :=
    reuseFromSix91 C hc hr s opened
  have paid : s.1.1 (pairKey site) = true := on
  obtain ⟨sameBook,sameMarks,_⟩ := rewritten91 s paid
  have go : Executes step twiceWhole91 x y :=
    (executes_append step Coupling.trial twiceTail91 x y).2 ⟨s,served,tail⟩
  have totalBill : charge twiceWhole91 = keys := by
    rw [twiceWhole91,charge_append,Coupling.cost.2.1,price,Finset.union_self]
  refine ⟨a,j,w,ad,served,firstM,off,firstW,on,carrier,met,freeSix,one,two,motion,secondW,keep,
    ⟨sameBook,sameMarks,fieldEq⟩,secondAd,r,met',go,⟨⟨y,go⟩,?_⟩,totalBill,fun ε => ?_⟩
  · change calibration gTwo (charge twiceWhole91) ≤ cap C gTwo
    rw [totalBill]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
  · rw [bill86,totalBill,ServingMotion.exact_bill site,mul_comm]
end
end Seeker.Lineage091
end
