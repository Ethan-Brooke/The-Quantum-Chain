/-
name: APFVoid_With_two_gate_checks_for_each_bank_and_one_common_choice_of_two_waits_just_one_branch_of_each_check_runs_and_a_row_is_a_wait_fixed_by_its_settings
title: With two gate checks for each bank and one common choice of two waits, just one branch of each check runs, and a row is a wait fixed by its settings
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 037, signed multiplicity from two gate checks (Closet void/rail-families-096), 23 December 2026, 14:08. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. sees, binary, pulseCost: each check reads one gate of one bank.
 2. one, supplied, transfer: any list, with the futures of the flight of its laps.
note: The two waits and the offers are supplied. The senses of the checks are free. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TwoChecksForEachBankWithTwoWaitsInCommon
import Theorems.Thm_APFVoid_On_096_any_list_of_settings_loaded_one_row_after_another_on_one_flight_is_prepared_for_three_units_and_two_lists_have_the_same_paid_futures_exactly_when_their_laps_agree
import Definitions.Def_APFVoid_RowsOfTwoSettingsLoadedOnOneFlight

set_option autoImplicit false

noncomputable section

namespace Astra.RailPulse096

open APFPaper1.Continuation APFOne LawsOfForm

open APFMark.Inside (twoModulators Wire)

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source kept state W)

open HeldPortGate (applyWire acted)

open UnitSeats096 (Seat)

open FamilyFlight096 (Plan Row Clock loadRow delay elapsed)

open LocalFlights096 (waiting rail resetListed)

open PortGate093 (flag)

theorem sees (p : Row) (n : ℕ) (i : Fin 2) (j x : Bool) :
    flag (test i j x) (waiting p.1 p.2 n) = true ↔ x=bit p i j := by
  change flag (test i j x) (UnitSeats096.held p.1 p.2) = true ↔ _
  rcases p with ⟨a,b⟩
  fin_cases i <;> cases j <;> cases x <;> fin_cases a <;> fin_cases b <;> decide +kernel

private theorem restore (p : Row) (n : ℕ) (i : Fin 2) (j x : Bool) :
    acted resetListed (acted (tap i j x) (waiting p.1 p.2 n)) = waiting p.1 p.2 n := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · have embedded (m : Seeker.Contact.Memory) (f : Form) :
          APFMark.Inside.drawCell twoModulators.dims m (embed f)=f := by
        induction f <;> simp_all [APFMark.Inside.drawCell,embed]
      funext k
      change APFMark.Inside.drawCell _ _ (embed (kept.2.1 k)) = _
      rw [embedded]; fin_cases k <;> rfl
    · funext k; fin_cases k <;> rfl

theorem binary (d : Drive) (p : Row) (n : ℕ) (i : Fin 2) (j x : Bool) (t : Room) :
    Executes step (pulse d i j x) (waiting p.1 p.2 n) t ↔
    x=bit p i j ∧ t=waiting p.1 p.2 (n+cost d j x) := by
  have fly := (HeldPortFlight.flight (cost d j x) (waiting p.1 p.2 n)).1
  rw [FamilyFlight096.advance] at fly
  have check (s u : Room) : Executes step (ask i j x) s u ↔
      flag (test i j x) s=true ∧ u=acted (tap i j x) s := by
    constructor
    · rintro ⟨_,⟨_,rfl⟩,_,⟨hit,rfl⟩,rfl⟩; exact ⟨hit,rfl⟩
    · rintro ⟨hit,rfl⟩; exact ⟨_,⟨trivial,rfl⟩,_,⟨hit,rfl⟩,rfl⟩
  rw [pulse,executes_append]
  constructor
  · rintro ⟨_,prior,flight⟩
    obtain ⟨_,pre,post⟩ := (executes_append step _ _ _ _).mp prior
    obtain ⟨yes,rfl⟩ := (check _ _).mp pre
    obtain ⟨_,⟨_,rfl⟩,rfl⟩ := post
    have eq := restore p n i j x
    change Executes step _ (acted resetListed (acted (tap i j x) (waiting p.1 p.2 n))) _ at flight
    rw [eq] at flight
    exact ⟨(sees _ _ _ _ _).mp yes,(Seeker.Pair083.reached83 _ flight).symm.trans (Seeker.Pair083.reached83 _ fly)⟩
  · rintro ⟨yes,rfl⟩
    refine ⟨_,(executes_append step _ _ _ _).mpr ⟨_,(check _ _).mpr
      ⟨(sees _ _ _ _ _).mpr yes,rfl⟩,?_⟩,fly⟩
    exact ⟨_,⟨trivial,rfl⟩,restore _ _ _ _ _⟩

theorem pulseCost (d : Drive) (i : Fin 2) (j x : Bool) :
    charge (pulse d i j x) ⊆ keys := by
  have check : charge (ask i j x) ⊆ keys := by
    change keptFrag _ _ _ (.marks (0,0) (.wire twoModulators (tap i j x))) ∪
        ((∅ : Finset (Fin 2)).map (inrE gTwo) ∪ ∅) ⊆ keys
    rw [Finset.union_empty]; apply Finset.union_subset (Seeker.Dispatch.wireCost _)
    intro k h; obtain ⟨a,ha,_⟩ := Finset.mem_map.mp h; exact (Finset.notMem_empty a ha).elim
  have reset : charge (applyWire resetListed) ⊆ keys := by
    change keptFrag _ _ _ (.marks (0,0) (.wire twoModulators _)) ∪ ∅ ⊆ keys
    rw [Finset.union_empty]; exact Seeker.Dispatch.wireCost _
  rw [pulse,charge_append,charge_append,(HeldPortFlight.flight _ kept).2,Finset.union_empty]
  exact Finset.union_subset check reset

private theorem eachBank (d : Drive) (p : Row) (n : ℕ) (i : Fin 2) :
    Executes step (bank d p i) (waiting p.1 p.2 n)
      (waiting p.1 p.2 (n+clock d (if i=0 then p.1 else p.2))) := by
  rw [clock,← Nat.add_assoc]
  exact (executes_append step _ _ _ _).mpr ⟨_,(binary _ p _ _ _ _ _).mpr ⟨rfl,rfl⟩,
    (binary _ p _ _ _ _ _).mpr ⟨rfl,rfl⟩⟩

theorem one (d : Drive) (p : Row) (n : ℕ) :
    Executes step (row d p) (state n) (state (n+delay (clock d) p)) ∧ charge (row d p) ⊆ keys := by
  constructor
  · have reset (m : ℕ) : Executes step HeldRoute096.clean (waiting p.1 p.2 m) (state m) := by
      have h := HeldRoute096.cleanRun (waiting p.1 p.2 m)
      change Executes step _ _ ((state m).1,kept.2) at h
      rwa [← (EmissionMultiplicity.flightBook m).2] at h
    rw [delay,← Nat.add_assoc]
    exact (executes_append step _ _ _ _).mpr ⟨_,(executes_append step _ _ _ _).mpr
      ⟨_,(executes_append step _ _ _ _).mpr ⟨_,FamilyFlight096.loaded _ _,eachBank _ p _ 0⟩,
        eachBank _ p _ 1⟩,reset _⟩
  · have h := FamilyFlight096.rowCharge (clock d) p p
    rw [FamilyFlight096.offer,charge_append,charge_append,charge_append] at h
    have old := Finset.union_subset_iff.mp h
    have start := (Finset.union_subset_iff.mp (Finset.union_subset_iff.mp old.1).1).1
    have costBank (i : Fin 2) : charge (bank d p i) ⊆ keys := by
      rw [bank,charge_append]; exact Finset.union_subset (pulseCost _ _ _ _) (pulseCost _ _ _ _)
    rw [row,charge_append,charge_append,charge_append]
    exact Finset.union_subset (Finset.union_subset (Finset.union_subset start (costBank _)) (costBank _)) old.2

theorem supplied (d : Drive) (l : Plan) :
    Executes step (run d l) source (state (2+elapsed (clock d) l)) ∧ charge (run d l)=keys := by
  induction l with
  | nil => exact EmissionMultiplicity.launch 2
  | cons p ps ih =>
    have h : 2+elapsed (clock d) (p::ps)=2+elapsed (clock d) ps+delay (clock d) p := by
      simp [elapsed]; omega
    rw [h,run,charge_append,ih.2,Finset.union_eq_left.mpr (one d p 0).2]
    exact ⟨(executes_append step _ _ _ _).mpr ⟨_,ih.1,(one _ _ _).1⟩,rfl⟩

theorem transfer (d : Drive) (l : Plan) (C : NNReal) {g : Ctx} (w : Word Fr gTwo g) :
    InClass C gTwo source ⟨g,(run d l).append w⟩ ↔
    InClass C gTwo source ⟨g,(FamilyFlight096.word (clock d) l).append w⟩ := by
  rw [FamilyFlight096.future]
  change (_ ∧ ((charge _).card:NNReal) ≤ _) ↔ _
  rw [charge_append,(supplied _ _).2]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨y,go⟩
    obtain ⟨_,pre,tail⟩ := (executes_append step _ _ _ _).mp go
    rw [(Seeker.Pair083.reached83 _ pre).symm.trans (Seeker.Pair083.reached83 _ (supplied d l).1)] at tail
    exact ⟨_,tail⟩
  · rintro ⟨y,go⟩
    exact ⟨_,(executes_append step _ _ _ _).mpr ⟨_,(supplied _ _).1,go⟩⟩

end Astra.RailPulse096
