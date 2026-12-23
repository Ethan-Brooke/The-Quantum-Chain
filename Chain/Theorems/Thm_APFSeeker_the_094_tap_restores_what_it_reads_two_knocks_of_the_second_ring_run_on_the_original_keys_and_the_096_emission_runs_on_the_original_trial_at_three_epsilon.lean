/-
name: APFSeeker_the_094_tap_restores_what_it_reads_two_knocks_of_the_second_ring_run_on_the_original_keys_and_the_096_emission_runs_on_the_original_trial_at_three_epsilon
title: The 094 tap restores what it reads, two knocks of the second ring run on the original keys, and the 096 emission runs on the original trial at three epsilon
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Seeker (354), Closet branch seeker/354-intake-20261221, 21 December 2026, the spans of his trials 084, 091, 093, 094 and 156
 that Void's two files use; research, carried under record 196. Definitions are placed apart from theorems; a definition's "private"
 is dropped for that; one definition already in the tree (portCell) is imported and not repeated. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. The relative read compares the second ring's two marks with the first's. Its probe runs exactly where the answer is the one
    asked for, and it adds no record to the original service.
 2. The tap of 094, its restoring wire, the matching reads and the two knocks of the second ring all keep records only among the
    three original keys. The tap and the restoring leave the memory form by form as it was.
 3. The whole return of 094, with its service, keeps exactly the three original keys.
 4. On the original trial, the first service and six ticks leave at each of the two ports the whole cell of 096, whose opposed parts
    are 4 and -4. The second service then runs, the task holds, and the whole costs three epsilon.
note: Suppliers for the two emission files that follow, and no new trial. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheWordsOfTrial094AndTheEmissionOf096ThatTheTwoEmissionFilesUse

set_option autoImplicit false

section

open APFPaper1.Continuation APFPaper6.TurnRule3 APFMark.Inside LawsOfForm APFOne.TurnWriter

namespace APFOne.RelativeRead

theorem reads_relative (s : St gTwo) : reported (report s) = code s := by
  let a := value (s.2.2 4)
  let b := value (s.2.2 8)
  let c := value (s.2.2 13)
  let d := value (s.2.2 17)
  change (selB (eqB a b) (eqB a c) (eqB b d) || (!true),
          selB (eqB a b) (eqB a d) (eqB a c) || (!true)) = compareBits (a,b) (c,d)
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

end APFOne.RelativeRead

end

section

open APFPaper1.Continuation APFPaper6.TurnRule3 APFMark.Inside LawsOfForm APFOne.TurnWriter

namespace APFOne.RelativeRead

private theorem hi_ok (want : Outputs) (s : St gTwo) :
    runs (checkOwn 0) (tested want s) ↔ (code s).1 = want.1 := by
  have bit := congrArg Prod.fst (reads_relative s)
  change (value ((report s).2.1 0) || (!true)) = (code s).1 at bit
  simp only [Bool.not_true,Bool.or_false] at bit
  rw [← bit]
  rcases want with ⟨a,b⟩
  cases a
  · change (!(value ((report s).2.1 0))) = true ↔ value ((report s).2.1 0) = false
    cases value ((report s).2.1 0) <;> decide
  · rfl

private theorem lo_ok (want : Outputs) (s : St gTwo) :
    runs (checkOwn 1) (tested want s) ↔ (code s).2 = want.2 := by
  have bit := congrArg Prod.snd (reads_relative s)
  change (value ((report s).2.1 1) || (!true)) = (code s).2 at bit
  simp only [Bool.not_true,Bool.or_false] at bit
  rw [← bit]
  rcases want with ⟨a,b⟩
  cases b
  · change (!(value ((report s).2.1 1))) = true ↔ value ((report s).2.1 1) = false
    cases value ((report s).2.1 1) <;> decide
  · rfl

theorem probe_executes (want : Outputs) (s y : St gTwo) :
    Executes step (probe want) s y ↔ code s = want ∧ y = tested want s := by
  constructor
  · rintro ⟨_,⟨_,rfl⟩,_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩
    exact ⟨Prod.ext ((hi_ok want s).mp a) ((lo_ok want s).mp b),rfl⟩
  · rintro ⟨ok,rfl⟩
    exact ⟨_,⟨trivial,rfl⟩,_,⟨(hi_ok want s).mpr (congrArg Prod.fst ok),rfl⟩,
      _,⟨(lo_ok want s).mpr (congrArg Prod.snd ok),rfl⟩,rfl⟩

theorem query_bill (p : V3) (want : Outputs) :
    resource gTwo ⟨gTwo,queryServe p want⟩ = resource gTwo (pKeepTwo p).val := by
  let B := resource gTwo (pKeepTwo p).val
  have empty (i : Fin 2) : keptFrag gTwo gTwo gTwo (checkOwn i) = ∅ := Finset.map_empty _
  have covered : keptFrag gTwo gTwo gTwo (writer want) ⊆ B := by
    intro r hr
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hr
    dsimp [B]
    rw [ServingMotion.original_records]
    exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  change keptFrag gTwo _ _ (writer want) ∪ (keptFrag gTwo _ _ (checkOwn 0) ∪ (keptFrag gTwo _ _ (checkOwn 1) ∪ B)) = B
  rw [empty,empty,Finset.empty_union,Finset.empty_union,Finset.union_eq_right.mpr covered]

end APFOne.RelativeRead

end

section

open APFPaper1.Continuation APFOne APFOne.OccupiedFlight APFMark.Inside

open Seeker.Dispatch (Room keys)

namespace Seeker.Load084

theorem once354 (s : Room) :
    Executes step once84 s (s.1, knockSecond s.2) ∧ charge once84 ⊆ keys := by
  refine ⟨⟨(s.1, knockSecond s.2), ⟨trivial, Prod.ext rfl (APFMark.Wired.each_knock_is_one_wire_of_the_context_of_two s.2).2.symm⟩, rfl⟩, ?_⟩
  change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators knockSecondWire)) ∪ ∅ ⊆ keys
  rw [Finset.union_empty]
  exact Seeker.Dispatch.wireCost knockSecondWire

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

theorem nineRuns91 (s t : Room) :
    (Executes step nineWord91 s t ↔ t = nineState91 s) ∧ charge nineWord91 = ∅ := by
  constructor
  · rw [nineWord91,executes_append]
    constructor
    · rintro ⟨u,left,right⟩
      rw [(lapRuns91 _ _).1.mp left] at right
      exact (sixRuns91 _ _).1.mp right
    · rintro rfl
      exact ⟨_,(lapRuns91 _ _).1.mpr rfl,(sixRuns91 _ _).1.mpr rfl⟩
  · rw [nineWord91,charge_append,(lapRuns91 s t).2,(sixRuns91 s t).2,Finset.union_self]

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

end Seeker.Reference093

end

section

open LawsOfForm APFPaper1.Continuation APFPaper6 APFOne APFOne.TurnWriter APFOne.OccupiedFlight

open APFMark.Inside APFOccupant.AnyRings APFOccupant.HeldRing APFOccupant.Sum508

open Seeker.Contact (Memory)

open Seeker.Families090 Seeker.Domain089 Seeker.Ports093

namespace Seeker.Held094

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

end Seeker.Handoff094

end

section

open LawsOfForm APFPaper1.Continuation APFPaper6 APFOne APFOne.TurnWriter APFOne.OccupiedFlight

open APFMark.Inside

open Seeker.Dispatch (Room keys)

namespace Seeker.Held094

theorem tapCost94 : charge tap94 ⊆ keys := by
  change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators tapWire94)) ∪ ∅ ⊆ keys
  rw [Finset.union_empty]
  exact Seeker.Dispatch.wireCost _

theorem resetRun94 (G : TiedGrid.St) (late : Bool) :
    Executes step reset94 (seen94 G late) (G,chart94 false (!late)) := by
  let m := chart94 false (!late)
  have back : runWire twoModulators.dims resetWire94 (seen94 G late).2 = m := by
    apply Prod.ext
    · rfl
    · funext j
      exact (a_cell_off_the_list_drawn_is_that_cell twoModulators.dims (seen94 G late).2 j).trans
        (a_cell_off_the_list_drawn_is_that_cell twoModulators.dims m j)
  exact ⟨(G,m),⟨trivial,Prod.ext rfl back.symm⟩,rfl⟩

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

private theorem probeCost94 (d : Bool) : charge (RelativeRead.probe (d,d)) ⊆ keys := by
  have h := RelativeRead.query_bill site (d,d)
  change charge ((RelativeRead.probe (d,d)).append (pKeepTwo site).val.2) = keys at h
  rw [charge_append] at h
  exact Finset.union_eq_right.mp h

theorem beforeCharge94 (schedule : Bool) : charge (before94 schedule) ⊆ keys := by
  cases schedule
  · exact probeCost94 false
  · change charge ((RelativeRead.probe (true,true)).append flightWord91) ⊆ keys
    rw [charge_append,(lapRuns91 (start94 true) (start94 true)).2,Finset.union_empty]
    exact probeCost94 true

theorem fullCharge94 (schedule : Bool) : charge (full94 schedule) = keys := by
  rw [full94,charge_append,show charge sameWord.val.2 = keys from cost.2.1,
    Finset.union_eq_right.mpr (beforeCharge94 _)]

end Seeker.Handoff094

end

section

open APFPaper1.Continuation APFPaper6 LawsOfForm APFOne APFOne.TurnWriter APFOne.OccupiedFlight

open APFMark.Inside APFOccupant.HeldRing

open Seeker.Contact (Memory)

open Seeker.Dispatch (keys)

open Seeker.Load084

namespace Seeker.Held094

theorem toggleRun94 (G : TiedGrid.St) :
    Executes step twoKnocks94 (G,chart94 false false) (G,afterKnocks94) :=
  (executes_append step once84 once84 _ _).2
    ⟨_,(once354 (G,chart94 false false)).1,(once354 (G,knockSecond (chart94 false false))).1⟩

theorem toggleKeys94 : charge twoKnocks94 ⊆ keys := by
  rw [twoKnocks94,charge_append,Finset.union_self]
  exact (once354 (Seeker.Ports093.launch93 (chart94 false false) 0 0)).2

theorem togglePins94 (i : Fin 2) : afterKnocks94.1 i = marked := by fin_cases i <;> rfl

theorem insideRaw94 :
    afterKnocks94.2 9 = Form.cross (Form.cross marked) ∧ (chart94 false true).2 9 = marked := ⟨rfl,rfl⟩

theorem rawDiff94 : afterKnocks94 ≠ chart94 false true := by
  intro same
  have eq := congrArg (fun m : Memory => m.2 9) same
  change afterKnocks94.2 9 = (chart94 false true).2 9 at eq
  rw [insideRaw94.1,insideRaw94.2] at eq
  exact (by decide : Form.cross (Form.cross marked) ≠ marked) eq

end Seeker.Held094

end

section

open APFPaper1.Continuation APFPaper6 APFOne APFOne.OccupiedFlight APFOne.FieldContinuation

open Seeker.Dispatch (keys)

open Seeker.Held094 Seeker.Handoff094

namespace Seeker.Choice094

theorem returnCharge94 (b : Bool) : charge (returnWord94 b) = keys := by
  rw [returnWord94,charge_append,fullCharge94,Finset.union_eq_right.mpr resetCost94]

theorem pathCharge94 (b : Bool) : charge (path94 b) = keys := by
  rw [path94,charge_append,returnCharge94,Finset.union_eq_right.mpr tapCost94]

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

theorem resetRaw94 : terminal reset94 (terminal tap94 raw94) = raw94 ∧ raw94 ≠ start94 false := by
  constructor
  · apply Prod.ext
    · rfl
    · apply Prod.ext
      · funext i
        exact (togglePins94 i).symm
      · funext j
        exact (a_cell_off_the_list_drawn_is_that_cell twoModulators.dims (terminal tap94 raw94).2 j).trans
          (a_cell_off_the_list_drawn_is_that_cell twoModulators.dims raw94.2 j)
  · exact fun eq => rawDiff94 (congrArg Prod.snd eq)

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

theorem emitted (m : Memory) (r : Bool) :
    (atSix91 (flatFinish m)).1.2 site (port93 r) = portCell := by
  change fly (fly (flatFinish m).1.2) site (port93 r) = portCell
  have loc : (flatFinish m).1.2 = onlyAtJ site site (APFOne.CornerScalar.joint zeroGain singlet) := by
    change APFOne.CornerScalar.field zeroGain (onlyAtJ site site singlet) = _
    rw [APFOne.CornerScalar.localized]
  rw [loc]
  cases r <;> decide +kernel

theorem opposedSum (m : Memory) :
    let x := atSix91 (flatFinish m)
    portData93 x false = portVector ∧ portData93 x true = portVector ∧
      (family93 x).sum = (![8,-8] : Vec 2) := by
  intro x
  have atPort (r : Bool) : portData93 x r = portVector := by
    change opposed93 ((atSix91 (flatFinish m)).1.2 site (port93 r)) = _
    rw [emitted]
    funext k; fin_cases k <;> rfl
  refine ⟨atPort false,atPort true,?_⟩
  simp only [family93,List.sum_cons,List.sum_nil,add_zero,atPort]
  funext k; fin_cases k <;> decide +kernel

theorem onOriginalTrial (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    let x := start site b named83
    let s := flatFinish named83
    let p := atSix91 s
    let y := ServingMotion.finish (againAtHome91 s)
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    Executes step sameWord.val.2 x s ∧ Executes step nextSix91 s p ∧
    (family93 p).sum = (![8,-8] : Vec 2) ∧
    Executes step sameWord.val.2 p y ∧ satisfies C hr y ∧
    Executes step twiceWhole91 x y ∧ InClass C gTwo x ⟨gTwo,twiceWhole91⟩ ∧
    charge twiceWhole91 = keys ∧ ∀ ε : NNReal, bill86 ε twiceWhole91 = 3*ε := by
  intro x s p y
  obtain ⟨member,word,_,_,first,_,_,_,_,_,_,six,_,_,_,_,_,_,_,second,task,allRun,ad,price,bill⟩ :=
    namedReturn91 C hc hr b
  exact ⟨member,word,first,six,(opposedSum named83).2.2,second,task,allRun,ad,price,bill⟩

end Seeker.Note156

end
