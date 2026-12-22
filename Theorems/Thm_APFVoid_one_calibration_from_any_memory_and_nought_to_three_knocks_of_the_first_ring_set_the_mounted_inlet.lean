/-
name: APFVoid_one_calibration_from_any_memory_and_nought_to_three_knocks_of_the_first_ring_set_the_mounted_inlet
title: One calibration from any memory, and nought to three knocks of the first ring, set the mounted inlet
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. For every starting memory there is one calibration after which 0, 1, 2 or 3 knocks of the first ring show the setting on the
    display: alike, off, opposed, off.
 2. The grid and its book are the same at all four, and the three original keys cover the words.
note: The inlet is mounted from outside: its spatial connections are assumed, and an old native word cannot supply them (FiveTrials093). A conditional apparatus, not a new input. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheSettingReadFromTheDisplayAndTheWordsThatShowIt
import Theorems.Thm_APFVoid_a_two_port_relay_mounted_at_the_inlet_gives_plus_four_nought_or_minus_four_and_leaves_every_other_cell_as_it_was
import Theorems.Thm_APFVoid_all_four_phases_are_sent_from_one_starting_room_and_the_displayed_second_member_fixes_the_second_port_and_the_writer
import Definitions.Def_APFVoid_TheTwoPortRelayMountedAtTheInletOfWriter093ItsSettingsAndTheFieldEachGives
import Definitions.Def_APFVoid_TheHeldModulatorSentThroughTheSecondPortOfWriter093ItsFlightItsGateItsWordsAndItsMeasuredReadings

set_option autoImplicit false

namespace Astra.InletControl093

open APFPaper1.Continuation APFPaper6 APFOne

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open Seeker.Trial150 (LocalWord)

open Seeker.Relay196 (present bank)

open Seeker.Prepare150 (nextPhase reached atPhase)

open Seeker.Return (settled order)

open Astra.PortDelivery093 Astra.PortSettings093 Astra.PortGate093

open Astra.InletRelay093 (Setting)

private theorem afterSettle (s : Room) (p : Fin 4) (h : atPhase 0 s p) :
    atPhase 0 (settled s) p := by
  have eq := (Seeker.Return.pairRun order s).2.2.2.1
  change Seeker.Return.L (settled s) = GateOrder.run order (Seeker.Return.L s) at eq
  change Seeker.Return.L s = _ at h
  change Seeker.Return.L (settled s) = _
  rw [eq,h]; fin_cases p <;> decide +kernel

private theorem knockGrid (n : ℕ) (s : Room) : (reached 0 n s).1 = s.1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private theorem displayPrice : charge present ⊆ keys := by
  rw [Seeker.Relay196.present,Seeker.Relay196.storeWord,charge_append,charge_append,charge_append]
  exact Finset.union_subset (Finset.union_subset (Finset.union_subset (Seeker.Knock132.nativeCost 1)
    (Seeker.Relay196.sendCost _)) (Seeker.Relay196.sendCost _)) (Seeker.Relay196.sendCost _)

/-- All settings share one calibration from the arbitrary starting memory.
    The only setting-dependent action after calibration is the number of first-ring knocks. -/
theorem controls (m : Memory) :
    ∃ n : Fin 4, let x := tuned n (start m)
    ∀ k : Fin 4, let w := (tune n).append (stage k)
    let y := panel k x
    Executes step w (start m) y ∧ charge w ⊆ keys ∧
      y.1 = (start m).1 ∧ command y = setting k := by
  obtain ⟨n,run,fee,grid,phase⟩ := choose (start m) 0
  refine ⟨n,?_⟩
  intro x k w y
  have fix : nextPhase 0 k.val = k := by fin_cases k <;> decide +kernel
  have hk := Seeker.Prepare150.go 0 (settled x) 0 phase k.val
  rw [fix] at hk
  have pre := preparedAt (tuned k x) k (afterSettle _ _ hk) 0
  have passData := Seeker.Return.pairRun order x
  have dial : Executes step (tune k) x (tuned k x) :=
    (executes_append step _ _ _ _).2 ⟨_,passData.1,Seeker.Prepare150.runs ..⟩
  have full := (executes_append step _ _ _ _).2 ⟨_,run,(executes_append step _ _ _ _).2
    ⟨_,(executes_append step _ _ _ _).2 ⟨_,dial,pre.1⟩,Seeker.Relay196.presentRuns _⟩⟩
  refine ⟨full,?_,?_,?_⟩
  · change charge ((tune n).append (((tune k).append (prepare 0)).append present)) ⊆ keys
    rw [charge_append,charge_append,charge_append]
    apply Finset.union_subset fee
    apply Finset.union_subset _ displayPrice
    apply Finset.union_subset _ pre.2.1
    rw [tune,charge_append,passData.2.1,Finset.empty_union]
    exact Seeker.Prepare150.cost _ _
  · exact (Seeker.Drive197.bankGrid _).trans (pre.2.2.1.trans
      ((knockGrid k.val (settled x)).trans (passData.2.2.1.trans grid)))
  · have flagAt (j : Fin 4) : flag (question j) y = true ↔ j=k := by
      exact (selects (p:=k) (side:=0) pre.2.2.2 j).trans
        ⟨And.right,fun eq => ⟨rfl,eq⟩⟩
    simp [command,setting,flagAt,eq_comm]

end Astra.InletControl093
