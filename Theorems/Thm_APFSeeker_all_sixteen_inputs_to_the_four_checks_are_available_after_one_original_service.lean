/-
APF Foundation Ledger — private research, Seeker 295
name: APFSeeker_all_sixteen_inputs_to_the_four_checks_are_available_after_one_original_service
title: All sixteen inputs to the four checks are available after one original service
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 220, 291, 293, 294 and master c9a3405e.
statement: All sixteen inputs to the four checks are available after one original service. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_one_common_schedule_resolves_the_pair_and_recovers_the_original_profile

set_option autoImplicit false

namespace Seeker.Switch295

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (readCell)
open Seeker.Frame194 Seeker.Axes277
open Seeker.Domain089 (context89)
open APFMark.Inside (twoModulators Wire runWire)
open Seeker.Destination291
open APFTwoG (NumG)
open APFTwoG.MarkWorld (Rc relay SideOpen)
open Seeker.Orbit101 (laps101 room101)
open Seeker.Reference292
open APFPaper6.TurnRule3 (V3)
open Seeker.Home293 (fits)
open APFTwoG.TwoWays (jquarter)
open Seeker.Track294 (view turn checked)
open APFSib.Predictor (run SameFuture)

theorem around (i k : Fin 4) :
    i = k ∨ i+1 = k ∨ i+1+1 = k ∨ i+1+1+1 = k := by
  revert i k
  decide +kernel

theorem cover (a d : Pair) : ∃ xs : List Bool, xs.length ≤ 6 ∧
    run Track294.extend (xs.map some) a = d := by
  rcases a with ⟨i,j⟩
  rcases d with ⟨k,l⟩
  have target : ∃ ys : List Bool, ys.length ≤ 3 ∧
      run Track294.extend (ys.map some) (k,j) = (k,l) := by
    rcases around j l with rfl|rfl|rfl|rfl
    · exact ⟨[],by decide,rfl⟩
    · exact ⟨[false],by decide,rfl⟩
    · exact ⟨[false,false],by decide,rfl⟩
    · exact ⟨[false,false,false],by decide,rfl⟩
  obtain ⟨ys,m,g⟩ := target
  rcases around i k with rfl|rfl|rfl|rfl
  · exact ⟨ys,by omega,g⟩
  · exact ⟨true::ys,by simp only [List.length_cons]; omega,g⟩
  · exact ⟨true::true::ys,by simp only [List.length_cons]; omega,g⟩
  · exact ⟨true::true::true::ys,by simp only [List.length_cons]; omega,g⟩

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    ∃ a : Pair, (∀ b, HeldGrid138.OriginalRun C hr b 0 ∧
        served C hr b (startLeg 0 0) home a) ∧
      ∀ d : Pair, ∃ xs : List Bool, xs.length ≤ 6 ∧ ∀ b : Bool,
        let w := Track294.commanded 0 (startLeg 0 0) (xs.map some)
        let s := Track294.stageAt 0 home (xs.map some)
        served C hr b w s d ∧
        (∀ e, ready C b (buildWord script w e) ↔ e = d) ∧
        served C hr b (buildWord script w d) (run update script s) d ∧
        Withdraw191.joined C hr b w (buildWord script w d) s (run update script s) := by
  obtain ⟨a,g⟩ := originalPair C hc hr
  refine ⟨a,g,fun d => ?_⟩
  obtain ⟨xs,m,eq⟩ := cover a d
  refine ⟨xs,m,fun b => ?_⟩
  have h := Track294.realizeSchedule (g b).2 0 (xs.map some)
  rw [eq] at h
  exact ⟨h,answer h,(trial h).2.2⟩

end Seeker.Switch295
