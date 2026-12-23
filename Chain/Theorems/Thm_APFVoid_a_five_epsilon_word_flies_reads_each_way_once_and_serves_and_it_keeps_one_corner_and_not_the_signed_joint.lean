/-
name: APFVoid_a_five_epsilon_word_flies_reads_each_way_once_and_serves_and_it_keeps_one_corner_and_not_the_signed_joint
title: A five-epsilon word flies, reads each way once, and serves, and it keeps one corner and not the signed joint
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. After the flight, a make of each way at two places localizes the field; the original writer and keeper run; the bill is five.
 2. It is allowed exactly at a capacity of at least five. Each of the two choices keeps one corner of the return.
 3. With either sign on either heading: keeping the reference forces an empty second port, and each signed pair is not nought.
note: The 093 trial as supplied: its fields, its joint grammar and its original service. A calibrated instrument, and no input is replaced. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheTwoReadingsAfterTheTwelveTickFlightAndWhatTheWriterThenWrites
import Theorems.Thm_APFVoid_twelve_plain_ticks_carry_each_selected_heading_to_the_second_port_with_coefficient_minus_six_and_bring_the_reference_there_too
import Definitions.Def_APFVoid_TheTwelveTickFlightOfTheOnePacketStartAndTheTwoSelectedColumns

set_option autoImplicit false

set_option cbv.warning false

namespace Astra.RecombinedRead093

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open TicksBeforePair (site)

open TwoWaysGrid (zeroJ onlyAtJ madeFirstF madeSecondF)

open TwoWays (Joint2)

open Seeker.Derivation (sameWord)

open Seeker.Trial150 (LocalWord)

open Seeker.Contact (Memory)

open Seeker.Orbit101 (laps101 lapRun101 lapCharge101)

open OccupiedFlight (charge charge_append)

open PortFlight093 (writerAt)

open PortDelivery093 (start finish service measuredPort)

open RecombinedFlight093 (cut Q tagged)

theorem arrived (m : Memory) : (cut m).1.2 site Q = measuredPort :=
  PortFlight093.delayedPort

theorem run (b : Bool) (m : Memory) : Executes step (sampledFlight b) (start m) (readout b m) := by
  apply (executes_append step _ _ _ _).2
  refine ⟨cut m,lapRun101 _ _,_,⟨?_,rfl⟩,_,⟨?_,rfl⟩,rfl⟩
  · change ∃ p, TwoWays.secondOpen b ((cut m).1.2 p Q)
    refine ⟨site,?_⟩
    rw [arrived]; cases b <;> unfold TwoWays.secondOpen MarkWorld.SideOpen <;> decide +kernel
  · change ∃ q, TwoWays.firstOpen (!b) (madeSecondF Q b (cut m).1.2 site q)
    refine ⟨Q,?_⟩
    simp only [madeSecondF,arrived]
    cases b
    · change (TwoWays.gainSecond false measuredPort).1 ≠ (⟨0,0,0,0⟩ : Num4)
      decide +kernel
    · change (TwoWays.gainSecond true measuredPort).2 ≠ (⟨0,0,0,0⟩ : Num4)
      decide +kernel

theorem localize (b : Bool) (m : Memory) :
    (readout b m).1.2 = onlyAtJ site Q (taken b) := by
  funext p q
  change madeFirstF site (!b) (madeSecondF Q b (cut m).1.2) p q = _
  by_cases hp : p = site <;> by_cases hq : q = Q <;>
    cases b <;> simp [madeFirstF,madeSecondF,hp,hq,onlyAtJ,taken,arrived,TwoWays.gainFirst,zeroJ]

theorem writer (b : Bool) (m : Memory) : writerAt 2 (readout b m).1.2 = wrote b := by
  rw [localize]; cases b <;> decide_cbv

theorem cuts (b : Bool) (m : Memory) :
    (readout b m).1.2 site site = zeroJ ∧ (readout b m).1.2 site Q = taken b ∧
    taken b ≠ tagged ∧ taken b ≠ RecombinedFlight093.times (-1) tagged ∧
    wrote b ≠ zeroJ ∧ wrote b ≠ FixedControls093.kept 4 ∧ wrote b ≠ FixedControls093.kept (-4) := by
  rw [localize]; cases b <;> decide +kernel

theorem price (b : Bool) : (charge (whole b)).card = 5 ∧
    ∀ ε : NNReal, Seeker.Price086.bill86 ε (whole b) = 5*ε := by
  have cost : (charge (whole b)).card = 5 := by
    change (charge ((sampledFlight b).append Seeker.Coupling.trial)).card = 5
    rw [charge_append,Seeker.Coupling.cost.2.1,sampledFlight,charge_append,lapCharge101,Finset.empty_union,
      show Seeker.Dispatch.keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
    cases b <;> decide +kernel
  refine ⟨cost,fun ε => ?_⟩
  change ε * ((charge (whole b)).card : NNReal) = 5 * ε
  rw [cost]; norm_num; ring

/-- Either terminal sampling choice runs from the original launch through the old writer and keeper. -/
theorem serviced (C : NNReal) (hr : Respects C) (b : Bool) (m : Memory) :
    Executes step (whole b) (start m) (finish (readout b m)) ∧
    Seeker.Return.satisfies C hr (finish (readout b m)) ∧
    (PortDelivery093.written (readout b m)).1.2 site site = wrote b ∧
    ∀ ε : NNReal, Seeker.Price086.bill86 ε (whole b) = 5*ε := by
  have live : writerAt 2 (readout b m).1.2 ≠ zeroJ := by
    rw [writer]; cases b <;> decide +kernel
  obtain ⟨go,task⟩ := service C hr _ live
  refine ⟨(executes_append step _ _ _ _).2 ⟨_,run b m,go⟩,task,?_,(price b).2⟩
  change (if site = site ∧ site = site then writerAt 2 _ else zeroJ) = _
  rw [if_pos (And.intro rfl rfl),writer]

/-- Admission of this particular executed word, including the exact test for a later suffix. -/
theorem admission (C : NNReal) (hr : Respects C) (b : Bool) (m : Memory) :
    (InClass C gTwo (start m) ⟨gTwo,whole b⟩ ↔ 5 ≤ cap C gTwo) ∧
    ∀ {g : Ctx} (u : Word Fr gTwo g),
      InClass C gTwo (start m) ⟨g,(whole b).append u⟩ ↔
        (∃ z, Executes step u (finish (readout b m)) z) ∧
          calibration gTwo (charge (whole b) ∪ charge u) ≤ cap C gTwo := by
  have go := (serviced C hr b m).1
  have n : calibration gTwo (charge (whole b)) = 5 := by
    change ((charge (whole b)).card : NNReal) = 5
    rw [(price b).1]; rfl
  exact ⟨⟨fun h => n ▸ h.2,fun h => ⟨⟨_,go⟩,n.symm ▸ h⟩⟩,
    fun u => Seeker.Close124.fitsAfter C _ go u⟩

/-- Fix either heading's sign independently. Keeping either version of the
    reference forces a blank second port, while each signed pair is nonzero. -/
theorem fixedSigned (m : Memory) (w : LocalWord) {y : Seeker.Dispatch.Room}
    (go : Executes step w (start m) y) (ref : FixedTrials093.retained m w y) (a b : Bool) :
    y.1.2 site Q ≠ TwoWays.jadd
      (RecombinedFlight093.times (if a then 1 else -1) (WordBranches093.selected true))
      (RecombinedFlight093.times (if b then 1 else -1) (WordBranches093.selected false)) ∧
    ¬ ∃ z, Executes step sameWord.val.2 y z := by
  have old := FiveTrials093.outcomes m w go ref
  refine ⟨?_,old.2.2.2.2.2⟩
  rw [show y.1.2 site Q = zeroJ from old.2.1]
  cases a <;> cases b <;> decide +kernel

end Astra.RecombinedRead093
