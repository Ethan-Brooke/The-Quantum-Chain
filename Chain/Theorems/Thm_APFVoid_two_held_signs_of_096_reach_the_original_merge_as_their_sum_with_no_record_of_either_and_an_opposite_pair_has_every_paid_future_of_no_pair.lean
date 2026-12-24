/-
name: APFVoid_two_held_signs_of_096_reach_the_original_merge_as_their_sum_with_no_record_of_either_and_an_opposite_pair_has_every_paid_future_of_no_pair
title: Two held signs of 096 reach the original merge as their sum with no record of either, and an opposite pair has every paid future of no pair
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, two held rings into the 096 merge (Closet void/held-rings-into-merge-096), 23 December 2026, message 034; research, carried under record 196. Definitions are placed apart from theorems, a definition's "private" is
 dropped for that, and raised limits are taken out. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. setup, onHeld, executes, cost, billed: from one launch, five preparations: two signs in each way, or none. Exactly one of three offers runs on each, at five units in all.
 2. deliveredSum: what arrives is sixteen times the sum beside one reference.
 3. deletion: an opposite pair, in either order, and no pair at all have the same paid futures at every capacity.
 4. equalSums, atFive, terminal, booked: with room for five, two preparations have the same paid futures exactly when their sums agree.
 5. literalInlet: no word at all brings these preparations to the older four-packet form.
note: So on this receiver a pair of opposites leaves nothing. The sum is made by the question put to the two together, and not by two contributions that arrive apart. How a general family does it is open. The general input of oriented multiplicity is not derived. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_FivePreparationsOfTwoSignsOrNoneOn096AndTheWholeWordOfEach
import Theorems.Thm_APFVoid_on_096_two_phases_are_held_at_one_cut_and_of_three_fixed_offers_exactly_the_one_that_fits_their_sum_runs_and_wipes_them_before_either_is_read_alone
import Theorems.Thm_APFVoid_on_096_a_packet_picked_at_one_of_three_ports_after_two_laps_comes_through_the_original_merge_as_sixteen_times_minus_two_nought_or_two_beside_one_reference
import Definitions.Def_APFVoid_TwoPhasesHeldAtOneCutOf096AndThreeOffersThatAskOfBoth
import Definitions.Def_APFVoid_ThreePortsOfOneFlightOf096AndWhatTheMergeDelivers

set_option autoImplicit false

noncomputable section

namespace Astra.HeldIntoMerge

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Frame194 (paired)

open EmissionMultiplicity (W kept source)

open HeldPortGate (base setting initial held count guardWord screened sign)

open HeldPortFlight (position travel finish weight bright ask fees)

open TicksBeforePair (site)

theorem meter (o : Offer) : weight (route o) = sum o := by
  cases o with
  | none => rfl
  | some p => exact HeldPortGate.valueCount _ _

theorem setup (o : Offer) : Executes step (start o) source (ready o) ∧ charge (start o) = keys ∧
    (ready o).1 = kept.1 := by
  cases o with
  | none =>
    exact ⟨(executes_append step _ _ _ _).mpr ⟨_,HeldPortGate.fromLaunch.1,rfl⟩,
      by rw [start,charge_append,HeldPortGate.fromLaunch.2]; exact Finset.union_empty _,rfl⟩
  | some p =>
    exact ⟨(executes_append step _ _ _ _).mpr ⟨_,HeldPortGate.fromLaunch.1,(HeldPortGate.prepared p.1 p.2).1⟩,
      by rw [start,charge_append,HeldPortGate.fromLaunch.2]; change keys ∪ charge (setting _ _) = _
         rw [HeldPortGate.noSettingFee,Finset.union_empty],rfl⟩

theorem onHeld (s : Room) (a b : Bool) (h : paired s (HeldRoute096.phase a,HeldRoute096.phase b))
    (grid : s.1 = kept.1) (k : Fin 3) :
    Executes step ((screen k).append (travel k)) s (finish k) ↔ k = count a b := by
  constructor
  · intro ex
    obtain ⟨_,pre,_⟩ := (executes_append step _ _ _ _).mp ex
    obtain ⟨y,g,_⟩ := (executes_append step _ _ _ _).mp pre
    exact (HeldPortGate.selected _ _ _ h _).mp ((HeldPortGate.guardRuns _ _ _).mp g).1
  · intro eq
    have g := (HeldPortGate.guardRuns s k _).mpr ⟨(HeldPortGate.selected _ _ _ h _).mpr eq,rfl⟩
    have reset := HeldRoute096.cleanRun (screened k s)
    change Executes step _ _ (s.1,kept.2) at reset
    rw [grid] at reset
    exact (executes_append step _ _ _ _).mpr ⟨_,(executes_append step _ _ _ _).mpr ⟨_,g,reset⟩,
      HeldPortFlight.reached k⟩

private theorem guard (o : Offer) (k : Fin 3) :
    PortGate093.flag (HeldPortGate.question k) (ready o) = true ↔ k = route o := by
  cases o with
  | none => exact HeldPortGate.emptySelects k
  | some p => exact HeldPortGate.selected _ _ _ (HeldPortGate.prepared p.1 p.2).2.2 k

theorem executes (o : Offer) (k : Fin 3) (t : Room) :
    Executes step (circuit o k) source t ↔ k=route o ∧ t=finish k := by
  have selected (eq : k=route o) : Executes step (circuit o k) source (finish k) := by
    have g := (HeldPortGate.guardRuns (ready o) k _).mpr ⟨(guard o k).mpr eq,rfl⟩
    have reset := HeldRoute096.cleanRun (screened k (ready o))
    change Executes step _ _ ((ready o).1,kept.2) at reset
    rw [(setup o).2.2] at reset
    exact (executes_append step _ _ _ _).mpr ⟨_,(executes_append step _ _ _ _).mpr
      ⟨_,(setup o).1,(executes_append step _ _ _ _).mpr ⟨_,g,reset⟩⟩,HeldPortFlight.reached k⟩
  constructor
  · intro ex
    obtain ⟨_,pre,_⟩ := (executes_append step _ _ _ _).mp ex
    obtain ⟨z,st,sc⟩ := (executes_append step _ _ _ _).mp pre
    obtain ⟨_,g,_⟩ := (executes_append step _ _ _ _).mp sc
    rw [(Seeker.Pair083.reached83 _ st).symm.trans (Seeker.Pair083.reached83 _ (setup o).1)] at g
    have eq := (guard o k).mp ((HeldPortGate.guardRuns _ _ _).mp g).1
    exact ⟨eq,(Seeker.Pair083.reached83 _ ex).symm.trans (Seeker.Pair083.reached83 _ (selected eq))⟩
  · rintro ⟨eq,rfl⟩; exact selected eq

theorem cost (o : Offer) (k : Fin 3) : charge (circuit o k) = fees k := by
  have screenFee : keys ∪ charge (screen k) = keys := by
    have h := HeldPortGate.cost false false k
    rw [HeldPortGate.before,charge_append,charge_append,charge_append,HeldPortGate.fromLaunch.2,
      HeldPortGate.noSettingFee,Finset.union_empty] at h
    rwa [screen,charge_append,← Finset.union_assoc]
  rw [circuit,charge_append,charge_append,(setup o).2.1,screenFee,(HeldPortFlight.prices k true).1]

theorem billed (o : Offer) (k : Fin 3) (C : NNReal) :
    InClass C gTwo source ⟨_,circuit o k⟩ ↔ k=route o ∧ 5 ≤ cap C gTwo := by
  change (_ ∧ ((charge _).card : NNReal) ≤ _) ↔ _
  rw [cost,(HeldPortFlight.prices k true).2.1]
  constructor
  · rintro ⟨⟨t,run⟩,fee⟩; exact ⟨((executes _ _ _).mp run).1,fee⟩
  · rintro ⟨eq,fee⟩; exact ⟨⟨_,(executes _ _ _).mpr ⟨eq,rfl⟩⟩,fee⟩

theorem future (o : Offer) {g : Ctx} (u : Word Fr gTwo g) (C : NNReal) :
    InClass C gTwo source ⟨_,(word o).append u⟩ ↔
    (∃ y, Executes step u (finish (route o)) y) ∧
      ((fees (route o) ∪ charge u).card : NNReal) ≤ cap C gTwo := by
  change (_ ∧ ((charge _).card : NNReal) ≤ _) ↔ _
  rw [charge_append,word,cost]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨y,go⟩
    obtain ⟨t,pre,tail⟩ := (executes_append step _ _ _ _).mp go
    exact ⟨y,((executes _ _ _).mp pre).2 ▸ tail⟩
  · rintro ⟨y,tail⟩
    exact ⟨y,(executes_append step _ _ _ _).mpr ⟨_,(executes _ _ _).mpr ⟨rfl,rfl⟩,tail⟩⟩

theorem terminal (o : Offer) (b : Bool) (C : NNReal) :
    InClass C gTwo source ⟨_,(word o).append (ask b)⟩ ↔ bright (route o) b ∧ 6 ≤ cap C gTwo := by
  rw [future,HeldPortFlight.asks,(HeldPortFlight.prices _ _).2.2]; rfl

theorem deliveredSum (o : Offer) (t : Room) (go : Executes step (word o) source t) :
    t.1.2 = TwoWaysGrid.onlyAtJ site site (⟨0,16*sum o,0,0⟩,⟨-32,0,0,0⟩) := by
  rw [((executes _ _ _).mp go).2,HeldPortFlight.delivered,← meter]
  rfl

theorem booked (o : Offer) (j : Fin 3) (C : NNReal) :
    InClass C gTwo source ⟨_,(word o).append (portRead j)⟩ ↔ route o=j ∧ 5 ≤ cap C gTwo := by
  have rd (k : Fin 3) : (∃ y, Executes step (portRead j) (finish k) y) ↔ k=j := by
    have bit : (finish k).1.1 (TiedGrid.wayRec false (0,0) (position j) true) = true ↔ k=j := by
      fin_cases k <;> fin_cases j <;> decide +kernel
    constructor
    · rintro ⟨_,_,⟨yes,_⟩,_⟩; exact bit.mp yes
    · intro eq; exact ⟨_,_,⟨bit.mpr eq,rfl⟩,rfl⟩
  have fee (k : Fin 3) : (fees k ∪ charge (portRead k)).card = 5 := by
    unfold fees
    rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
    fin_cases k <;> decide +kernel
  rw [future,rd]
  by_cases e : route o=j
  · rw [← e,fee]; rfl
  · simp [e]

theorem equalSums (o p : Offer) (C : NNReal) (budget : 6 ≤ cap C gTwo) :
    (∀ {g : Ctx} (u : Word Fr gTwo g),
      InClass C gTwo source ⟨_,(word o).append u⟩ ↔ InClass C gTwo source ⟨_,(word p).append u⟩) ↔
      sum o = sum p := by
  have tests : ∀ (i j : Fin 3), (∀ b : Bool, bright i b ↔ bright j b) → i=j := by
    unfold bright HeldPortFlight.weight; decide +kernel
  constructor
  · intro alike
    have tag := tests (route o) (route p) (fun b => by
      have h := alike (ask b)
      simpa only [terminal,budget,and_true] using h)
    rw [← meter,← meter,tag]
  · intro same g u
    rw [← meter,← meter] at same
    have inj : Function.Injective HeldPortFlight.weight := by intro i j; fin_cases i <;> fin_cases j <;> decide
    rw [future,future,inj same]

theorem atFive (o p : Offer) (C : NNReal) (budget : 5 ≤ cap C gTwo) :
    (∀ {g : Ctx} (u : Word Fr gTwo g),
      InClass C gTwo source ⟨_,(word o).append u⟩ ↔ InClass C gTwo source ⟨_,(word p).append u⟩) ↔
      sum o = sum p := by
  constructor
  · intro alike
    have h := alike (portRead (route p))
    rw [booked,booked] at h
    have eq := (h.mpr ⟨rfl,budget⟩).1
    rw [← meter,← meter,eq]
  · intro same g u
    rw [← meter,← meter] at same
    have inj : Function.Injective HeldPortFlight.weight := by intro i j; fin_cases i <;> fin_cases j <;> decide
    rw [future,future,inj same]

theorem deletion (a : Bool) (C : NNReal) {g : Ctx} (u : Word Fr gTwo g) :
    InClass C gTwo source ⟨_,(word (some (a,!a))).append u⟩ ↔
    InClass C gTwo source ⟨_,(word none).append u⟩ := by
  rw [future,future]; cases a <;> rfl

theorem literalInlet {h : Ctx} (o : Offer) (w : Word Fr gTwo h) (y : St h)
    (go : Executes step w (ready o) y) (a b c d : GaussianInt) :
    y.1.2 ≠ FourPortSource.lineup a b c d := by
  intro exactInlet
  have ref := (FourPortSource.preimage w _ _ go (exactInlet ▸ FourPortSource.calibrated a b c d)).1
  rw [(show (ready o).1.2 = kept.1.2 from congrArg Prod.snd (setup o).2.2)] at ref
  obtain ⟨n,home,_⟩ := ref
  fin_cases n <;> revert home <;> decide +kernel

end Astra.HeldIntoMerge
