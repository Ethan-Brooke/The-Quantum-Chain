/-
name: APFVoid_on_096_a_held_phase_picks_the_route_of_each_slot_and_any_history_of_routes_picked_so_has_the_paid_futures_of_its_counts
title: On 096, a held phase picks the route of each slot, and any history of routes picked so has the paid futures of its counts
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, two held routes, Closet void/held-route-counts-096, 23 December 2026, message 033; research, carried under record 196. Definitions are placed apart from theorems, a definition's "private" is dropped for that,
 and raised limits are taken out. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. member: from one room, two phases can be set; of the same two offers exactly the one that fits the phase runs, and it wipes the setting and sends its way round once, on the same three keys.
 2. fromSource, fullTransfer: a run of slots set one after another gives any list of routes, with one bill and the same paid futures as the clock alone.
 3. firstChange: at the first tick the two offers already differ at one place of the grid.
note: Which phase goes with which way is a choice of instrument. The members are set one after another on one occupant. The general input of oriented multiplicity is not derived. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_ASlotOn096WhoseRouteIsPickedByAHeldPhase
import Theorems.Thm_APFVoid_on_096_what_can_follow_a_history_of_two_routes_is_fixed_by_how_many_of_each_there_were_and_a_mixed_pair_is_told_from_no_pair_at_the_whole_three_keys
import Theorems.Thm_APFVoid_all_four_phases_are_sent_from_one_starting_room_and_the_displayed_second_member_fixes_the_second_port_and_the_writer
import Definitions.Def_APFVoid_HistoriesOfTwoRoutesOn096TheirCountsAndTheQuestionsAskedOfThem
import Definitions.Def_APFVoid_TheHeldModulatorSentThroughTheSecondPortOfWriter093ItsFlightItsGateItsWordsAndItsMeasuredReadings

set_option autoImplicit false

noncomputable section

namespace Astra.HeldRoute096

open APFPaper1.Continuation APFOne LawsOfForm

open APFMark.Inside (Wire twoModulators drawCell runWire)

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Relay196 (present bank)

open Astra.EmissionMultiplicity (W kept source)

open Astra.PortGate093 (prepare ready inspect flag question flagged)

open Astra.PortSettings093 (tune tuned)

open Astra.TwoRouteCounts096 (block room advance aCount bCount)

private theorem literal (s : Seeker.Contact.Memory) (f : Form) :
    drawCell twoModulators.dims s (embed f) = f := by
  induction f <;> simp_all [drawCell,embed]

theorem cleanRun (s : Room) : Executes step clean s (s.1,kept.2) := by
  have sets : runWire twoModulators.dims cleanWire s.2 = kept.2 := by
    apply Prod.ext <;> funext k <;> apply literal
  exact ⟨_,⟨trivial,rfl⟩,Prod.ext rfl sets⟩

private theorem afterFlag (b : Bool) (s : Room) (yes : flag (question (phase b)) s = true) :
    Executes step (offer b) s (advance b (s.1,kept.2)) := by
  apply (executes_append step _ _ _ _).mpr
  refine ⟨_,(executes_append step _ _ _ _).mpr ⟨_,
    (PortGate093.inspectIff _ _ _).mpr ⟨yes,rfl⟩,cleanRun _⟩,(TwoRouteCounts096.legal _ _).1⟩

private theorem admissible (b : Bool) (s : Room) :
    (∃ y, Executes step (offer b) s y) ↔ flag (question (phase b)) s = true := by
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨_,pre,_⟩ := (executes_append step _ _ _ _).mp h
    obtain ⟨_,test,_⟩ := (executes_append step _ _ _ _).mp pre
    exact ((PortGate093.inspectIff _ _ _).mp test).1
  · exact fun h => ⟨_,afterFlag b s h⟩

private theorem displayCost : charge present ⊆ keys := by
  rw [present,Seeker.Relay196.storeWord,charge_append,charge_append,charge_append]
  exact Finset.union_subset (Finset.union_subset (Finset.union_subset (Seeker.Knock132.nativeCost 1)
    (Seeker.Relay196.sendCost _)) (Seeker.Relay196.sendCost _)) (Seeker.Relay196.sendCost _)

private theorem offerCost (b : Bool) (s : Room) : charge (offer b) ⊆ keys := by
  rw [offer,charge_append,(TwoRouteCounts096.legal b s).2,Finset.union_empty,charge_append]
  apply Finset.union_subset (PortGate093.inspectCost _)
  change keptFrag _ _ _ (.marks (0,0) (.wire twoModulators cleanWire)) ∪ ∅ ⊆ keys
  rw [Finset.union_empty]; exact Seeker.Dispatch.wireCost cleanWire

theorem member (s : Room) (b : Bool) : ∃ n : Fin 4,
    Executes step (preparePhase n) s (display n s) ∧ (display n s).1 = s.1 ∧
    (∀ k : Bool, (∃ y, Executes step (offer k) (display n s) y) ↔ k = b) ∧
    Executes step ((preparePhase n).append (offer b)) s (advance b (s.1,kept.2)) ∧
    charge ((preparePhase n).append (offer b)) ⊆ keys := by
  obtain ⟨n,run,cost,grid,held⟩ := PortSettings093.choose s (phase b)
  obtain ⟨set,fee,same,hp⟩ := PortGate093.preparedAt _ _ held 0
  have pre : Executes step (preparePhase n) s (display n s) :=
    (executes_append step _ _ _ _).mpr ⟨_,(executes_append step _ _ _ _).mpr
      ⟨_,run,set⟩,Seeker.Relay196.presentRuns _⟩
  have eq : (display n s).1 = s.1 := (Seeker.Drive197.bankGrid _).trans (same.trans grid)
  have test (k : Bool) : flag (question (phase k)) (display n s) = true ↔ k=b := by
    have sel := PortGate093.selects (p := phase b) (side := 0) hp (phase k)
    change _ ↔ _ at sel
    rw [show display n s = bank (ready 0 (tuned n s)) from rfl,sel]
    cases k <;> cases b <;> decide +kernel
  refine ⟨n,pre,eq,fun k => (admissible k _).trans (test k),?_,?_⟩
  · apply (executes_append step _ _ _ _).mpr
    refine ⟨_,pre,?_⟩
    have final := afterFlag b _ ((test b).mpr rfl)
    rwa [eq] at final
  · rw [charge_append,preparePhase,charge_append,charge_append]
    exact Finset.union_subset (Finset.union_subset (Finset.union_subset cost fee) displayCost) (offerCost b s)

/-- Repeated, independently prepared phase choices begin on the same original
launch. All successful blocks erase their temporary setting and keep the same
book and complete raw room as the corresponding clock-only history. -/
theorem fromSource (l : List Bool) : ∃ w : W, Routed l w ∧
    Executes step w source (room (aCount l) (bCount l)) ∧ charge w = keys := by
  induction l with
  | nil => exact ⟨TwoRouteCounts096.trial [],.start,TwoRouteCounts096.supplied []⟩
  | cons b l ih =>
    obtain ⟨earlier,routed,prev,paid⟩ := ih
    obtain ⟨n,_,_,_,next,cost⟩ := member (room (aCount l) (bCount l)) b
    have orbit := (TwoRouteCounts096.legal b (room (aCount l) (bCount l))).1
    obtain ⟨t,first,last⟩ := (executes_append step _ _ _ _).mp (TwoRouteCounts096.supplied (b::l)).1
    have before := (Seeker.Pair083.reached83 _ first).symm.trans
      (Seeker.Pair083.reached83 _ (TwoRouteCounts096.supplied l).1)
    subst t
    have endpoint := (Seeker.Pair083.reached83 _ orbit).symm.trans (Seeker.Pair083.reached83 _ last)
    refine ⟨earlier.append ((preparePhase n).append (offer b)),.slot routed b n,?_,?_⟩
    · apply (executes_append step _ _ _ _).mpr
      exact ⟨_,prev,endpoint ▸ next⟩
    · rw [charge_append,paid,Finset.union_eq_left.mpr cost]

private theorem suffix {g : Ctx} (w : W) (u : Word Fr gTwo g) (t : Room)
    (reached : Executes step w source t) :
    (∃ z, Executes step (w.append u) source z) ↔ ∃ z, Executes step u t z := by
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨v,hv,tail⟩ := (executes_append step _ _ _ _).mp h
    exact ⟨z,((Seeker.Pair083.reached83 _ hv).symm.trans (Seeker.Pair083.reached83 _ reached)) ▸ tail⟩
  · rintro ⟨z,h⟩; exact ⟨z,(executes_append step _ _ _ _).mpr ⟨_,reached,h⟩⟩

theorem fullTransfer (l : List Bool) : ∃ w : W, Routed l w ∧
    Executes step w source (room (aCount l) (bCount l)) ∧ charge w = keys ∧
    ∀ (C : NNReal) {g : Ctx} (u : Word Fr gTwo g),
    InClass C gTwo source ⟨g,w.append u⟩ ↔
    InClass C gTwo source ⟨g,(TwoRouteCounts096.trial l).append u⟩ := by
  obtain ⟨w,real,reached,cost⟩ := fromSource l
  refine ⟨w,real,reached,cost,?_⟩
  intro C g u
  change (_ ∧ ((charge _).card : NNReal) ≤ _) ↔ (_ ∧ ((charge _).card : NNReal) ≤ _)
  rw [suffix _ _ _ reached,suffix _ _ _ (TwoRouteCounts096.supplied l).1,
    charge_append,charge_append,cost,(TwoRouteCounts096.supplied l).2]

/-- At the very first native tick of the first routed slot, the two alternatives
already differ in a concrete grid cell relative to the original kept field. -/
theorem firstChange :
    let p : APFPaper6.TurnRule3.V3 := ⟨0,1,0⟩
    (APFPaper6.TwoWaysGrid.tickFirst 1 kept.1.2 p TicksBeforePair.site).1.r = -4 ∧
    APFPaper6.TwoWaysGrid.tickSecond 1 kept.1.2 p TicksBeforePair.site = APFPaper6.TwoWaysGrid.zeroJ := by
  decide +kernel

end Astra.HeldRoute096
